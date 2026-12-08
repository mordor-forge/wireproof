//! `wireproof extract`: law maps from a document, through an LLM, then
//! deterministic validation before anything is written or registered.

use std::io::Write;
use std::path::PathBuf;

use serde::Serialize;
use wireproof_core::graph::{LawMap, Severity, validate_law_map};
use wireproof_core::registry::{IndexEntry, Registry};
use wireproof_llm::{
    CommandIngestor, DocumentIngestor, OpenAiCompatClient, OpenAiCompatConfig, PlainTextIngestor,
    extract_law_maps,
};

use super::{json_out, w};
use crate::io::write_json;
use crate::{CliError, Outcome};

/// An OpenAI-compatible chat endpoint, as given on the command line. There is
/// deliberately no field for the key itself: only the name of the environment
/// variable holding it, so the secret never appears in `ps` or shell history.
#[derive(Debug, Clone)]
pub struct LlmArgs {
    /// Base URL, e.g. `http://127.0.0.1:8080/v1`.
    pub base_url: String,
    /// Model name.
    pub model: String,
    /// Environment variable holding the API key (none for keyless endpoints).
    pub api_key_env: Option<String>,
    /// Per-request timeout in seconds.
    pub timeout_secs: u64,
    /// Retries after a transient failure.
    pub max_retries: u32,
}

impl LlmArgs {
    /// Builds the client, validating the endpoint and checking that the key
    /// variable (when named) is set. Errors name the variable, never its value.
    pub(crate) fn client(&self) -> Result<OpenAiCompatClient, CliError> {
        let api_key_env = self.api_key_env.clone().unwrap_or_default();
        if !api_key_env.is_empty() && std::env::var_os(&api_key_env).is_none_or(|v| v.is_empty()) {
            return Err(CliError::Usage(format!(
                "--api-key-env: environment variable `{api_key_env}` is not set"
            )));
        }
        let config = OpenAiCompatConfig {
            api_key_env,
            timeout_secs: self.timeout_secs,
            max_retries: self.max_retries,
            ..OpenAiCompatConfig::local(self.base_url.clone(), self.model.clone())
        };
        OpenAiCompatClient::new(config).map_err(|e| CliError::Usage(format!("LLM endpoint: {e}")))
    }
}

/// Arguments of `wireproof extract`.
#[derive(Debug, Clone)]
pub struct ExtractArgs {
    /// Document to read.
    pub document: PathBuf,
    /// Extraction command template (`{input}` in an argument, never the
    /// program); empty reads the document as UTF-8 text.
    pub ingest_cmd: Vec<String>,
    /// LLM endpoint.
    pub llm: LlmArgs,
    /// Characters of document text sent to the model.
    pub max_chars: usize,
    /// Write each accepted map to `<dir>/<id>.json`.
    pub out_dir: Option<PathBuf>,
    /// Store each accepted map in this content-addressed registry.
    pub registry: Option<PathBuf>,
    /// JSON output.
    pub json: bool,
}

/// Longest map id accepted as a file name.
const MAX_ID_LEN: usize = 128;

/// Ids become file names under `--out-dir`, so they must not be able to name
/// another directory: `[A-Za-z0-9_][A-Za-z0-9_.-]*`, at most 128 bytes.
fn safe_id(id: &str) -> bool {
    let mut chars = id.chars();
    id.len() <= MAX_ID_LEN
        && matches!(chars.next(), Some(c) if c.is_ascii_alphanumeric() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '-'))
}

#[derive(Debug, Serialize)]
struct Accepted {
    id: String,
    digest: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    written: Option<PathBuf>,
    #[serde(skip_serializing_if = "Option::is_none")]
    registered: Option<IndexEntry>,
    map: LawMap,
}

#[derive(Debug, Serialize)]
struct Rejected {
    candidate: String,
    reason: String,
}

#[derive(Debug, Serialize)]
struct ExtractReport {
    document: PathBuf,
    source_sha256: String,
    extractor: String,
    model: String,
    response_sha256: String,
    accepted: Vec<Accepted>,
    rejected: Vec<Rejected>,
}

/// `wireproof extract <document> --base-url --model [--ingest-cmd ...]`
///
/// Exit 0 when at least one map passed validation (and was written /
/// registered), 1 when the model answered but no map passed, 2 when the
/// document, the endpoint or an output could not be used.
pub fn extract(args: &ExtractArgs, out: &mut dyn Write) -> Outcome {
    if args.max_chars == 0 {
        return Err(CliError::Usage("--max-chars must be > 0".into()));
    }
    let client = args.llm.client()?;
    let ingestor: Box<dyn DocumentIngestor> = if args.ingest_cmd.is_empty() {
        Box::new(PlainTextIngestor::default())
    } else {
        Box::new(CommandIngestor::new(args.ingest_cmd.clone()))
    };
    let doc = ingestor
        .extract(&args.document)
        .map_err(|e| CliError::Usage(format!("{}: {e}", args.document.display())))?;
    let result = extract_law_maps(&client, &doc, args.max_chars)
        .map_err(|e| CliError::Usage(format!("extraction: {e}")))?;

    let mut rejected: Vec<Rejected> = result
        .rejected
        .into_iter()
        .map(|(candidate, reason)| Rejected { candidate, reason })
        .collect();
    let mut maps = Vec::new();
    for map in result.maps {
        let errors: Vec<String> = validate_law_map(&map)
            .into_iter()
            .filter(|i| i.severity == Severity::Error)
            .map(|i| format!("{:?} at {}: {}", i.code, i.location, i.message))
            .collect();
        let reason = if !safe_id(&map.id) {
            Some(format!(
                "id must match [A-Za-z0-9_][A-Za-z0-9_.-]* (at most {MAX_ID_LEN} bytes)"
            ))
        } else if !errors.is_empty() {
            Some(errors.join("; "))
        } else {
            None
        };
        match reason {
            Some(reason) => rejected.push(Rejected {
                candidate: map.id,
                reason,
            }),
            None => maps.push(map),
        }
    }

    let registry = match (&args.registry, maps.is_empty()) {
        (Some(dir), false) => Some(
            Registry::open_or_init(dir)
                .map_err(|e| CliError::Io(format!("{}: {e}", dir.display())))?,
        ),
        _ => None,
    };
    // `extract_law_maps` already rejected duplicate ids.
    let mut accepted = Vec::new();
    for map in maps {
        let written = match &args.out_dir {
            Some(dir) => {
                let path = dir.join(format!("{}.json", map.id));
                write_json(&path, &map)?;
                Some(path)
            }
            None => None,
        };
        let registered = match &registry {
            Some(reg) => Some(
                reg.put(&map)
                    .map_err(|e| CliError::Io(format!("registry: {e}")))?,
            ),
            None => None,
        };
        accepted.push(Accepted {
            id: map.id.clone(),
            digest: map.content_digest(),
            written,
            registered,
            map,
        });
    }

    let report = ExtractReport {
        document: doc.source,
        source_sha256: doc.source_sha256,
        extractor: doc.extractor,
        model: args.llm.model.clone(),
        response_sha256: result.response_sha256,
        accepted,
        rejected,
    };
    if args.json {
        json_out(out, &report)?;
    } else {
        let summary = format!(
            "from {} ({}; response sha256:{}), {} rejected",
            report.document.display(),
            report.extractor,
            report.response_sha256,
            report.rejected.len()
        );
        w(
            out,
            if report.accepted.is_empty() {
                format!("NO VALID MAPS {summary}")
            } else {
                format!("EXTRACTED {} law map(s) {summary}", report.accepted.len())
            },
        )?;
        for a in &report.accepted {
            let mut line = format!("  accept `{}` sha256:{}", a.id, a.digest);
            if let Some(p) = &a.written {
                line.push_str(&format!(" -> {}", p.display()));
            }
            if let Some(e) = &a.registered {
                line.push_str(&format!(" (registry seq {})", e.seq));
            }
            w(out, line)?;
        }
        for r in &report.rejected {
            w(out, format!("  reject `{}`: {}", r.candidate, r.reason))?;
        }
    }
    Ok(!report.accepted.is_empty())
}

#[cfg(test)]
mod tests {
    use super::safe_id;

    #[test]
    fn ids_cannot_escape_the_output_directory() {
        for ok in ["beam_rigidity", "Law-2.v1", "_x", "a"] {
            assert!(safe_id(ok), "{ok}");
        }
        for bad in [
            "", ".", "..", "../x", "a/b", "a\\b", ".hidden", "-flag", "a b", "é", "a\0",
        ] {
            assert!(!safe_id(bad), "{bad:?}");
        }
        assert!(safe_id(&"a".repeat(128)));
        assert!(!safe_id(&"a".repeat(129)));
    }
}
