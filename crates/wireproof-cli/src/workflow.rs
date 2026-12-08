//! `workflow.toml`: what `wireproof run` executes.
//!
//! ```toml
//! name = "thermal_stiffened_beam"
//!
//! [composition]            # either `file = "..."` or parents + mutation
//! parents = ["registry/compositions/beam_flexure.json"]
//! mutation = "registry/mutations/thermal_stiffened_beam.json"
//!
//! [lean]
//! source = "coupled_beam.lean"   # optional: proofs to check (statement-locked)
//! command = ["lean"]             # or ["lake", "env", "lean"] + project_dir
//! timeout_secs = 300
//!
//! [repair]                       # optional bounded proof repair
//! max_attempts = 3
//! [repair.llm]
//! base_url = "http://127.0.0.1:8888/v1"
//! model = "local-model"
//!
//! [numeric]
//! spec = "check_spec.json"
//!
//! [supervisor]
//! max_transient_retries = 2
//! ```
//!
//! Relative paths resolve against the workflow file's directory.

use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use wireproof_llm::OpenAiCompatConfig;

use crate::CliError;

/// Top-level workflow.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Workflow {
    /// Run name (also the default run directory name).
    pub name: String,
    /// Where the composition comes from.
    pub composition: CompositionSource,
    /// Lean stage settings.
    #[serde(default)]
    pub lean: LeanStage,
    /// Optional bounded proof repair.
    #[serde(default)]
    pub repair: Option<RepairStage>,
    /// Optional numeric check.
    #[serde(default)]
    pub numeric: Option<NumericStage>,
    /// Supervisor retry budget.
    #[serde(default)]
    pub supervisor: Supervisor,
}

/// A composition file, or parents plus a mutation plan.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompositionSource {
    /// Single composition JSON.
    #[serde(default)]
    pub file: Option<String>,
    /// Parent compositions merged before the mutation.
    #[serde(default)]
    pub parents: Vec<String>,
    /// Mutation plan applied to the merged parents.
    #[serde(default)]
    pub mutation: Option<String>,
}

fn default_lean_command() -> Vec<String> {
    vec!["lean".into()]
}

fn default_lean_timeout() -> u64 {
    300
}

/// Lean verification settings.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanStage {
    /// Hand-maintained Lean file to verify instead of the emitted defaults.
    #[serde(default)]
    pub source: Option<String>,
    /// Lean command prefix.
    #[serde(default = "default_lean_command")]
    pub command: Vec<String>,
    /// Working directory (Lake project) for the command.
    #[serde(default)]
    pub project_dir: Option<String>,
    /// Per-compilation timeout.
    #[serde(default = "default_lean_timeout")]
    pub timeout_secs: u64,
}

impl Default for LeanStage {
    fn default() -> Self {
        Self {
            source: None,
            command: default_lean_command(),
            project_dir: None,
            timeout_secs: default_lean_timeout(),
        }
    }
}

fn default_repair_attempts() -> u32 {
    3
}

/// Proof-repair settings.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RepairStage {
    /// Repair rounds.
    #[serde(default = "default_repair_attempts")]
    pub max_attempts: u32,
    /// OpenAI-compatible endpoint (the key is read from `api_key_env` at call time).
    pub llm: OpenAiCompatConfig,
}

/// Numeric check settings.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NumericStage {
    /// Path to the [`wireproof_runner::NumericCheckSpec`] JSON.
    pub spec: String,
}

fn default_retries() -> u32 {
    2
}

/// Supervisor limits.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Supervisor {
    /// Extra attempts for transient failures (tool missing, timeout, I/O).
    #[serde(default = "default_retries")]
    pub max_transient_retries: u32,
}

impl Default for Supervisor {
    fn default() -> Self {
        Self {
            max_transient_retries: default_retries(),
        }
    }
}

impl Workflow {
    /// Parses and validates `workflow.toml` text.
    pub fn parse(text: &str) -> Result<Self, CliError> {
        let wf: Self =
            toml::from_str(text).map_err(|e| CliError::Usage(format!("workflow.toml: {e}")))?;
        wf.check()?;
        Ok(wf)
    }

    /// Loads a workflow file.
    pub fn load(path: &Path) -> Result<Self, CliError> {
        Self::parse(&crate::io::read_text(path)?)
    }

    fn check(&self) -> Result<(), CliError> {
        let bad = |m: &str| Err(CliError::Usage(format!("workflow.toml: {m}")));
        if self.name.trim().is_empty()
            || !self
                .name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        {
            return bad("`name` must be non-empty [A-Za-z0-9_-]");
        }
        let c = &self.composition;
        match (&c.file, c.parents.is_empty(), &c.mutation) {
            (Some(_), true, None) => {}
            (None, false, Some(_)) => {}
            _ => {
                return bad(
                    "[composition] needs either `file`, or `parents` (non-empty) plus `mutation`",
                );
            }
        }
        if self.lean.command.is_empty() {
            return bad("[lean] `command` is empty");
        }
        if self.lean.timeout_secs == 0 {
            return bad("[lean] `timeout_secs` must be positive");
        }
        if let Some(r) = &self.repair {
            if r.max_attempts == 0 || r.max_attempts > 10 {
                return bad("[repair] `max_attempts` must be in 1..=10");
            }
            r.llm
                .validate()
                .map_err(|e| CliError::Usage(format!("workflow.toml [repair.llm]: {e}")))?;
        }
        if self.supervisor.max_transient_retries > 10 {
            return bad("[supervisor] `max_transient_retries` must be at most 10");
        }
        Ok(())
    }

    /// Every input file the run depends on, relative to `base`.
    pub fn input_files(&self) -> Vec<String> {
        let mut v = Vec::new();
        v.extend(self.composition.file.clone());
        v.extend(self.composition.parents.iter().cloned());
        v.extend(self.composition.mutation.clone());
        v.extend(self.lean.source.clone());
        v.extend(self.numeric.as_ref().map(|n| n.spec.clone()));
        v
    }
}

/// Resolves `rel` against `base` (absolute paths are kept).
pub fn resolve(base: &Path, rel: &str) -> PathBuf {
    let p = Path::new(rel);
    if p.is_absolute() {
        p.to_path_buf()
    } else {
        base.join(p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_the_documented_shape() {
        let wf = Workflow::parse(
            r#"
name = "demo"
[composition]
parents = ["a.json", "b.json"]
mutation = "m.json"
[lean]
source = "x.lean"
[numeric]
spec = "s.json"
"#,
        )
        .unwrap();
        assert_eq!(wf.lean.command, vec!["lean".to_string()]);
        assert_eq!(wf.supervisor.max_transient_retries, 2);
        assert_eq!(
            wf.input_files(),
            vec!["a.json", "b.json", "m.json", "x.lean", "s.json"]
        );
    }

    #[test]
    fn rejects_ambiguous_or_unknown_settings() {
        for text in [
            "name = \"x\"\n[composition]\nfile = \"a\"\nmutation = \"m\"\n",
            "name = \"x\"\n[composition]\n",
            "name = \"x y\"\n[composition]\nfile = \"a\"\n",
            "name = \"x\"\n[composition]\nfile = \"a\"\n[lean]\nrelax_tolerances = true\n",
            "name = \"x\"\n[composition]\nfile = \"a\"\n[supervisor]\nmax_transient_retries = 99\n",
        ] {
            assert!(Workflow::parse(text).is_err(), "accepted:\n{text}");
        }
    }
}
