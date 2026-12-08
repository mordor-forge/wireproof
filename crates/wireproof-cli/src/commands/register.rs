//! `wireproof register`: validated law maps and compositions into the
//! content-addressed registry, and `--verify` for the registry itself.

use std::io::Write;
use std::path::{Path, PathBuf};

use serde::Serialize;
use serde_json::Value;
use wireproof_core::graph::{
    Composition, LawMap, Severity, ValidationIssue, validate_composition, validate_law_map,
};
use wireproof_core::registry::{IndexEntry, ObjectKind, Registry, VerifyReport};

use super::{json_out, w};
use crate::io::read_json;
use crate::{CliError, Outcome};

/// What `wireproof register` expects its files to hold.
#[derive(Debug, Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum ArtifactKind {
    /// A composition when the JSON has `nodes`, a law map when it has `outputs`.
    Auto,
    /// A standalone law map.
    Map,
    /// A composition.
    Composition,
}

enum Artifact {
    Map(LawMap),
    Composition(Composition),
}

impl Artifact {
    fn load(path: &Path, kind: ArtifactKind) -> Result<Self, CliError> {
        let value: Value = read_json(path)?;
        let kind = match kind {
            ArtifactKind::Auto if value.get("nodes").is_some() => ArtifactKind::Composition,
            ArtifactKind::Auto if value.get("outputs").is_some() => ArtifactKind::Map,
            ArtifactKind::Auto => {
                return Err(CliError::Usage(format!(
                    "{}: neither a law map (`outputs`) nor a composition (`nodes`); pass --kind",
                    path.display()
                )));
            }
            k => k,
        };
        let schema = |e: serde_json::Error| {
            CliError::Usage(format!("{}: not a {kind:?}: {e}", path.display()))
        };
        Ok(match kind {
            ArtifactKind::Composition => {
                Self::Composition(serde_json::from_value(value).map_err(schema)?)
            }
            _ => Self::Map(serde_json::from_value(value).map_err(schema)?),
        })
    }

    fn kind(&self) -> ObjectKind {
        match self {
            Self::Map(_) => ObjectKind::LawMap,
            Self::Composition(_) => ObjectKind::Composition,
        }
    }

    fn id(&self) -> &str {
        match self {
            Self::Map(m) => &m.id,
            Self::Composition(c) => &c.id,
        }
    }

    /// Error-severity findings; empty when the artifact may be stored.
    fn errors(&self) -> Vec<ValidationIssue> {
        let issues = match self {
            Self::Map(m) => validate_law_map(m),
            Self::Composition(c) => validate_composition(c).issues,
        };
        issues
            .into_iter()
            .filter(|i| i.severity == Severity::Error)
            .collect()
    }

    fn put(&self, reg: &Registry) -> Result<IndexEntry, CliError> {
        match self {
            Self::Map(m) => reg.put(m),
            Self::Composition(c) => reg.put(c),
        }
        .map_err(|e| CliError::Io(format!("registry: {e}")))
    }
}

#[derive(Debug, Serialize)]
struct Registered {
    file: PathBuf,
    #[serde(flatten)]
    entry: IndexEntry,
    /// False when the registry already held these exact bytes.
    new: bool,
}

#[derive(Debug, Serialize)]
struct Invalid {
    file: PathBuf,
    kind: ObjectKind,
    id: String,
    issues: Vec<ValidationIssue>,
}

#[derive(Debug, Serialize)]
struct RegisterReport {
    registry: PathBuf,
    ok: bool,
    registered: Vec<Registered>,
    invalid: Vec<Invalid>,
    #[serde(skip_serializing_if = "Option::is_none")]
    verify: Option<VerifyReport>,
}

/// `wireproof register <registry_dir> [artifact.json...] [--kind] [--verify] [--json]`
///
/// All files are parsed and validated before any is stored: one invalid file
/// stores nothing and exits 1. `--verify` re-hashes every stored object first
/// and exits 1 (storing nothing) when one is corrupt or was tampered with.
pub fn register(
    dir: &Path,
    files: &[PathBuf],
    kind: ArtifactKind,
    verify: bool,
    json: bool,
    out: &mut dyn Write,
) -> Outcome {
    if files.is_empty() && !verify {
        return Err(CliError::Usage(
            "nothing to do: name artifact files to register and/or pass --verify".into(),
        ));
    }
    let artifacts = files
        .iter()
        .map(|f| Artifact::load(f, kind).map(|a| (f, a)))
        .collect::<Result<Vec<_>, _>>()?;
    let invalid: Vec<Invalid> = artifacts
        .iter()
        .filter_map(|(file, a)| {
            let issues = a.errors();
            (!issues.is_empty()).then(|| Invalid {
                file: (*file).clone(),
                kind: a.kind(),
                id: a.id().to_string(),
                issues,
            })
        })
        .collect();

    let registry = if files.is_empty() {
        Registry::open(dir)
    } else {
        Registry::open_or_init(dir)
    }
    .map_err(|e| CliError::Io(format!("{}: {e}", dir.display())))?;
    let verify = if verify {
        Some(
            registry
                .verify()
                .map_err(|e| CliError::Io(format!("{}: {e}", dir.display())))?,
        )
    } else {
        None
    };
    let intact = verify.as_ref().is_none_or(|v| v.problems.is_empty());

    let mut registered = Vec::new();
    if intact && invalid.is_empty() {
        for (file, a) in &artifacts {
            let known = registry
                .entries()
                .map_err(|e| CliError::Io(format!("registry: {e}")))?
                .len();
            let entry = a.put(&registry)?;
            registered.push(Registered {
                file: (*file).clone(),
                new: entry.seq as usize >= known,
                entry,
            });
        }
    }

    let report = RegisterReport {
        registry: registry.root().to_path_buf(),
        ok: intact && invalid.is_empty(),
        registered,
        invalid,
        verify,
    };
    if json {
        json_out(out, &report)?;
        return Ok(report.ok);
    }
    if let Some(v) = &report.verify {
        w(
            out,
            format!(
                "{} registry {}: {} entr{} checked, {} problem(s)",
                if v.problems.is_empty() {
                    "INTACT"
                } else {
                    "CORRUPT"
                },
                report.registry.display(),
                v.entries,
                if v.entries == 1 { "y" } else { "ies" },
                v.problems.len()
            ),
        )?;
        for p in &v.problems {
            w(out, format!("  problem {p}"))?;
        }
    }
    for r in &report.registered {
        w(
            out,
            format!(
                "registered {:?} `{}` sha256:{} (seq {}{})",
                r.entry.kind,
                r.entry.id,
                r.entry.digest,
                r.entry.seq,
                if r.new { "" } else { ", already present" }
            ),
        )?;
    }
    for i in &report.invalid {
        w(
            out,
            format!(
                "INVALID {:?} `{}` ({}): {} error(s)",
                i.kind,
                i.id,
                i.file.display(),
                i.issues.len()
            ),
        )?;
        for issue in &i.issues {
            w(
                out,
                format!(
                    "  error {:?} at {}: {}",
                    issue.code, issue.location, issue.message
                ),
            )?;
        }
    }
    if !report.ok && !files.is_empty() {
        w(out, "nothing was registered")?;
    }
    Ok(report.ok)
}
