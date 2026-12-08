//! Structured JSON extraction of candidate law maps from document text.
//!
//! The LLM only proposes; every candidate is parsed strictly into a
//! [`LawMap`] and checked by deterministic Rust (non-empty ids, unique port
//! names, well-formed domains) before it is accepted.

use std::collections::BTreeSet;

use serde::{Deserialize, Serialize};
use serde_json::Value;
use wireproof_core::graph::{LawMap, SourceRef};
use wireproof_core::sha256_hex;

use crate::client::{CompletionRequest, LlmClient, LlmError};
use crate::ingest::DocumentText;

/// Accepted and rejected candidates.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ExtractionResult {
    /// Candidates that passed the deterministic checks.
    pub maps: Vec<LawMap>,
    /// `(candidate index or id, reason)` for every rejected candidate.
    pub rejected: Vec<(String, String)>,
    /// SHA-256 of the raw LLM response.
    pub response_sha256: String,
}

const SYSTEM: &str = "You extract physical or mathematical laws from technical documents as JSON. \
Reply with a single JSON object {\"maps\": [...]} and nothing else. Each map has: id (snake_case), \
version, name, equation, lean_expr (Lean 4 term over the input symbols, type Rat), inputs and outputs \
(arrays of ports: name, symbol, unit_label, description, dimension as integer SI exponents \
{mass, length, time, current, temperature, amount, luminosity}, domain as {\"kind\": \"real\"|\"positive\"|\
\"non_negative\"} or {\"kind\": \"interval\", \"value\": {\"min\": x, \"max\": y, \"min_inclusive\": b, \
\"max_inclusive\": b}}), and assumptions (array of {id, expression, description}). Only report laws \
stated in the document.";

/// Extracts the JSON object from an LLM reply (tolerates Markdown fences and
/// surrounding prose).
pub fn parse_json_payload(content: &str) -> Result<Value, String> {
    let trimmed = content.trim();
    if let Ok(v) = serde_json::from_str::<Value>(trimmed) {
        return Ok(v);
    }
    let inner = if let Some(start) = trimmed.find("```") {
        let after = &trimmed[start + 3..];
        let after = after.split_once('\n').map_or(after, |(_, rest)| rest);
        after.split("```").next().unwrap_or(after)
    } else {
        trimmed
    };
    let (Some(a), Some(b)) = (inner.find('{'), inner.rfind('}')) else {
        return Err("no JSON object found in response".into());
    };
    serde_json::from_str(&inner[a..=b]).map_err(|e| format!("invalid JSON: {e}"))
}

fn check_map(map: &LawMap) -> Result<(), String> {
    if map.id.trim().is_empty() || map.name.trim().is_empty() {
        return Err("empty id or name".into());
    }
    if map.outputs.is_empty() {
        return Err("a law map needs at least one output".into());
    }
    let mut names = BTreeSet::new();
    for p in map.inputs.iter().chain(&map.outputs) {
        if p.name.trim().is_empty() || p.symbol.trim().is_empty() {
            return Err("port with empty name or symbol".into());
        }
        if !names.insert(p.name.as_str()) {
            return Err(format!("duplicate port `{}`", p.name));
        }
        p.domain
            .validate()
            .map_err(|e| format!("port `{}`: {e}", p.name))?;
    }
    Ok(())
}

/// Asks `llm` for law maps found in `doc` (text truncated to `max_chars`).
pub fn extract_law_maps(
    llm: &dyn LlmClient,
    doc: &DocumentText,
    max_chars: usize,
) -> Result<ExtractionResult, LlmError> {
    let text: String = doc.text.chars().take(max_chars).collect();
    let mut req = CompletionRequest::new(SYSTEM, format!("Document:\n\n{text}"));
    req.json_mode = true;
    req.temperature = Some(0.0);
    let resp = llm.complete(&req)?;
    let payload = parse_json_payload(&resp.content).map_err(LlmError::Decode)?;
    let candidates = payload
        .get("maps")
        .and_then(Value::as_array)
        .cloned()
        .ok_or_else(|| LlmError::Decode("response has no `maps` array".into()))?;

    let mut maps = Vec::new();
    let mut rejected = Vec::new();
    let mut ids = BTreeSet::new();
    for (i, candidate) in candidates.into_iter().enumerate() {
        let label = candidate
            .get("id")
            .and_then(Value::as_str)
            .map_or_else(|| format!("#{i}"), String::from);
        match serde_json::from_value::<LawMap>(candidate) {
            Err(e) => rejected.push((label, format!("schema: {e}"))),
            Ok(mut map) => match check_map(&map) {
                Err(reason) => rejected.push((label, reason)),
                Ok(()) if !ids.insert(map.id.clone()) => {
                    rejected.push((label, "duplicate map id".into()));
                }
                Ok(()) => {
                    if map.provenance.is_none() {
                        map.provenance = Some(SourceRef {
                            document: doc.source.display().to_string(),
                            locator: None,
                            sha256: Some(doc.source_sha256.clone()),
                        });
                    }
                    maps.push(map);
                }
            },
        }
    }
    Ok(ExtractionResult {
        maps,
        rejected,
        response_sha256: sha256_hex(resp.content.as_bytes()),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mock::ScriptedMockClient;
    use std::path::PathBuf;

    fn doc() -> DocumentText {
        DocumentText {
            source: PathBuf::from("beam.md"),
            source_sha256: sha256_hex(b"beam"),
            text: "The flexural rigidity is D = E I.".into(),
            extractor: "plain-text".into(),
        }
    }

    const GOOD: &str = r#"{"id":"beam_rigidity","version":"1","name":"Rigidity","equation":"D = E I",
      "lean_expr":"E * I",
      "inputs":[{"name":"E","symbol":"E","dimension":{"mass":1,"length":-1,"time":-2},"domain":{"kind":"positive"}},
                {"name":"I","symbol":"I","dimension":{"length":4},"domain":{"kind":"positive"}}],
      "outputs":[{"name":"D","symbol":"D","dimension":{"mass":1,"length":3,"time":-2},"domain":{"kind":"positive"}}]}"#;

    #[test]
    fn accepts_valid_and_rejects_invalid_candidates() {
        let bad_domain = GOOD.replace("beam_rigidity", "bad_domain").replace(
            r#"{"kind":"positive"}}],"#,
            r#"{"kind":"interval","value":{"min":5,"max":1}}}],"#,
        );
        let reply = format!(
            "Here you go:\n```json\n{{\"maps\": [{GOOD}, {bad_domain}, {{\"id\": \"junk\"}}, {GOOD}]}}\n```"
        );
        let llm = ScriptedMockClient::new([reply]);
        let r = extract_law_maps(&llm, &doc(), 10_000).unwrap();
        assert_eq!(r.maps.len(), 1);
        assert_eq!(r.maps[0].id, "beam_rigidity");
        assert_eq!(
            r.maps[0].provenance.as_ref().unwrap().sha256.as_deref(),
            Some(sha256_hex(b"beam").as_str())
        );
        let reasons: Vec<&str> = r.rejected.iter().map(|(id, _)| id.as_str()).collect();
        assert_eq!(reasons, vec!["bad_domain", "junk", "beam_rigidity"]);
        let req = &llm.requests()[0];
        assert!(req.json_mode);
        assert!(req.messages[1].content.contains("D = E I"));
    }

    #[test]
    fn payload_parsing() {
        assert!(parse_json_payload("{\"a\":1}").is_ok());
        assert!(parse_json_payload("prefix {\"a\": [1, {\"b\": 2}]} suffix").is_ok());
        assert!(parse_json_payload("no json here").is_err());
        let llm = ScriptedMockClient::new(["{\"nope\": 1}"]);
        assert!(matches!(
            extract_law_maps(&llm, &doc(), 100),
            Err(LlmError::Decode(_))
        ));
    }
}
