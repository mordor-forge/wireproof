//! Subcommand implementations. Each writes its report to `out` and returns
//! whether the verdict passed.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use serde::Serialize;
use wireproof_core::exec::{ExecLimits, run_bounded};
use wireproof_core::graph::{Composition, LawMap, Severity, validate_composition};
use wireproof_core::mutation::{
    MutationDiff, MutationOp, MutationPlan, apply_mutation, apply_plan,
};
use wireproof_core::receipts::{DiagnosticSeverity, ProofCertificate};
use wireproof_core::registry::Registry;
use wireproof_core::{
    RankOptions, rank_connections_with_options as rank_with_options, render_svg,
    run_fault_benchmark,
};
use wireproof_lean::{
    LeanError, LeanVerifier, MockLeanVerifier, SubprocessLeanVerifier, emit_lean as emit,
};
use wireproof_llm::{LlmClient, OpenAiCompatClient};
use wireproof_runner::{NumericCheckSpec, NumericRunner, SAFE_PATH, SubprocessRunner};

use crate::io::{parent_dir, pretty_json, read_json, write_atomic, write_json};
use crate::pipeline::{RunOptions, RunStatus, Services, Stage, run_workflow};
use crate::workflow::Workflow;
use crate::{CliError, Outcome};

mod extract;
mod register;
mod repair;

pub use extract::{ExtractArgs, LlmArgs, extract};
pub use register::{ArtifactKind, register};
pub use repair::{RepairArgs, repair};

fn w(out: &mut dyn Write, text: impl AsRef<str>) -> Result<(), CliError> {
    out.write_all(text.as_ref().as_bytes())
        .and_then(|()| out.write_all(b"\n"))
        .map_err(|e| CliError::Io(format!("stdout: {e}")))
}

fn json_out<T: Serialize + ?Sized>(out: &mut dyn Write, value: &T) -> Result<(), CliError> {
    out.write_all(pretty_json(value)?.as_bytes())
        .map_err(|e| CliError::Io(format!("stdout: {e}")))
}

/// `wireproof init <dir>`
pub fn init(dir: &Path, out: &mut dyn Write) -> Outcome {
    let registry =
        Registry::open_or_init(dir).map_err(|e| CliError::Io(format!("{}: {e}", dir.display())))?;
    for sub in ["maps", "compositions", "mutations"] {
        fs::create_dir_all(dir.join(sub))
            .map_err(|e| CliError::Io(format!("{}: {e}", dir.join(sub).display())))?;
    }
    w(
        out,
        format!(
            "initialized registry at {} (index.jsonl, objects/, maps/, compositions/, mutations/)",
            registry.root().display()
        ),
    )?;
    Ok(true)
}

#[derive(Debug, Serialize)]
struct ToolStatus {
    tool: String,
    available: bool,
    detail: String,
}

fn probe(argv: &[&str], path: Option<&str>) -> ToolStatus {
    let mut cmd = Command::new(argv[0]);
    cmd.args(&argv[1..]);
    if let Some(p) = path {
        cmd.env_clear().env("PATH", p);
    }
    let limits = ExecLimits {
        timeout: Duration::from_secs(30),
        max_output_bytes: 64 * 1024,
    };
    match run_bounded(&mut cmd, &limits) {
        Ok(o) if o.success() => {
            let text = format!("{}{}", o.stdout_text(), o.stderr_text());
            ToolStatus {
                tool: argv[0].to_string(),
                available: true,
                detail: text.lines().next().unwrap_or_default().trim().to_string(),
            }
        }
        Ok(o) => ToolStatus {
            tool: argv[0].to_string(),
            available: false,
            detail: format!("exit {:?}: {}", o.exit_code, o.stderr_text().trim()),
        },
        Err(e) => ToolStatus {
            tool: argv[0].to_string(),
            available: false,
            detail: e.to_string(),
        },
    }
}

/// Resolves the Lean binary from `--lean` or `WIREPROOF_LEAN_BIN`.
pub(crate) fn resolve_lean_bin(flag: Option<&str>) -> Option<String> {
    flag.filter(|s| !s.is_empty())
        .map(String::from)
        .or_else(|| {
            std::env::var("WIREPROOF_LEAN_BIN")
                .ok()
                .filter(|s| !s.is_empty())
        })
}

/// `wireproof doctor [--json]` (informational; always exits 0).
pub fn doctor(json: bool, lean: Option<&str>, out: &mut dyn Write) -> Outcome {
    let resolved = resolve_lean_bin(lean);
    let lean_bin = resolved.as_deref().unwrap_or("lean");
    let lean_status =
        match SubprocessLeanVerifier::with_command(vec![lean_bin.into()], None).probe_version() {
            Ok(v) => ToolStatus {
                tool: "lean".into(),
                available: true,
                detail: v,
            },
            Err(e) => ToolStatus {
                tool: "lean".into(),
                available: false,
                detail: e.to_string(),
            },
        };
    let checks = vec![
        lean_status,
        probe(&["lake", "--version"], None),
        // What numeric checks will see inside the sandbox.
        probe(&["python3", "--version"], Some(SAFE_PATH)),
    ];
    if json {
        json_out(out, &checks)?;
    } else {
        for c in &checks {
            let mark = if c.available { "ok     " } else { "missing" };
            w(out, format!("{mark} {:<8} {}", c.tool, c.detail))?;
        }
        w(
            out,
            "note: `cargo test --workspace` needs none of these; live Lean tests run with `-- --ignored`.",
        )?;
    }
    Ok(true)
}

/// `wireproof validate <composition.json> [--json]`
pub fn validate(path: &Path, json: bool, out: &mut dyn Write) -> Outcome {
    let comp: Composition = read_json(path)?;
    let report = validate_composition(&comp);
    if json {
        json_out(out, &report)?;
    } else {
        w(
            out,
            format!(
                "{} `{}` sha256:{}: {} error(s), {} warning(s)",
                if report.ok { "VALID" } else { "INVALID" },
                report.composition_id,
                report.composition_digest,
                report.error_count,
                report.warning_count
            ),
        )?;
        for i in &report.issues {
            let sev = if i.severity == Severity::Error {
                "error"
            } else {
                "warn "
            };
            w(
                out,
                format!("  {sev} {:?} at {}: {}", i.code, i.location, i.message),
            )?;
        }
    }
    Ok(report.ok)
}

fn json_files(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(dir)
        .map(|rd| {
            rd.filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| p.extension().is_some_and(|x| x == "json"))
                .collect()
        })
        .unwrap_or_default();
    v.sort();
    v
}

/// `wireproof rank-connections <registry_dir> [--top N] [--cross-domain-only] [--json]`
pub fn rank_connections(
    dir: &Path,
    top: Option<usize>,
    certified_ids: &[String],
    cross_domain_only: bool,
    json: bool,
    out: &mut dyn Write,
) -> Outcome {
    if !dir.is_dir() {
        return Err(CliError::Usage(format!(
            "{} is not a directory",
            dir.display()
        )));
    }
    let mut maps: BTreeMap<String, LawMap> = BTreeMap::new();
    let mut certified: BTreeSet<String> = certified_ids.iter().cloned().collect();
    if Registry::is_registry(dir) {
        let reg = Registry::open(dir).map_err(|e| CliError::Io(e.to_string()))?;
        for (_, m) in reg
            .list::<LawMap>()
            .map_err(|e| CliError::Io(e.to_string()))?
        {
            maps.entry(m.id.clone()).or_insert(m);
        }
        let comps = reg
            .list::<Composition>()
            .map_err(|e| CliError::Io(e.to_string()))?;
        for (_, comp) in &comps {
            for m in comp.maps.values() {
                maps.entry(m.id.clone()).or_insert_with(|| m.clone());
            }
        }
        for (_, cert) in reg
            .list::<ProofCertificate>()
            .map_err(|e| CliError::Io(e.to_string()))?
        {
            if !cert.passed {
                continue;
            }
            for (entry, comp) in &comps {
                if entry.digest == cert.composition_digest
                    || comp.content_digest() == cert.composition_digest
                {
                    certified.extend(comp.maps.keys().cloned());
                }
            }
        }
    }
    for p in json_files(&dir.join("maps")) {
        let m: LawMap = read_json(&p)?;
        maps.entry(m.id.clone()).or_insert(m);
    }
    for p in json_files(&dir.join("compositions")) {
        let c: Composition = read_json(&p)?;
        for m in c.maps.into_values() {
            maps.entry(m.id.clone()).or_insert(m);
        }
    }
    let list: Vec<LawMap> = maps.into_values().collect();
    let report = rank_with_options(
        &list,
        &certified,
        &RankOptions {
            top,
            cross_domain_only,
        },
    );
    if json {
        json_out(out, &report)?;
        return Ok(true);
    }
    w(
        out,
        format!(
            "{} maps, {} untyped port pairs: pruned {} by dimension, {} by domain, {} by assumptions -> {} feasible ({:.1}% pruned)",
            report.map_count,
            report.total_untyped_pairs,
            report.dimension_pruned,
            report.domain_pruned,
            report.assumption_pruned,
            report.feasible_checked,
            report.pruning_efficiency * 100.0
        ),
    )?;
    for (i, c) in report.ranked.iter().enumerate() {
        let domains = match (&c.src_domain, &c.dst_domain) {
            (Some(a), Some(b)) => format!("  ({a} -> {b})"),
            _ => String::new(),
        };
        w(
            out,
            format!(
                "{:>3}. {:.2}  {}.{} -> {}.{}  [{}]  {:?}{domains}",
                i + 1,
                c.score,
                c.src_map,
                c.src_port,
                c.dst_map,
                c.dst_port,
                c.dimension,
                c.compat
            ),
        )?;
    }
    let cl = &report.closure;
    w(
        out,
        format!(
            "proof reuse: {} certified law(s), {} certified chain(s), {} reusable, multiplier {:.2}",
            cl.certified_laws, cl.certified_chains, cl.reusable_total, cl.reuse_multiplier
        ),
    )?;
    Ok(true)
}

/// `wireproof mutate <parent> --op <plan|op> --out <child> [--diff-out] [--with ...]`
pub fn mutate(
    parent: &Path,
    with: &[PathBuf],
    op_path: &Path,
    child_out: &Path,
    diff_out: Option<&Path>,
    out: &mut dyn Write,
) -> Outcome {
    let mut parents: Vec<Composition> = vec![read_json(parent)?];
    for p in with {
        parents.push(read_json(p)?);
    }
    let raw: serde_json::Value = read_json(op_path)?;
    let (child, diff): (Composition, MutationDiff) = if let Ok(plan) =
        serde_json::from_value::<MutationPlan>(raw.clone())
    {
        let refs: Vec<&Composition> = parents.iter().collect();
        apply_plan(&refs, &plan).map_err(|e| CliError::Usage(format!("mutation: {e}")))?
    } else {
        let op: MutationOp = serde_json::from_value(raw).map_err(|e| {
            CliError::Usage(format!(
                "{}: neither a mutation plan nor a mutation op: {e}",
                op_path.display()
            ))
        })?;
        if !with.is_empty() {
            return Err(CliError::Usage(
                "--with needs a mutation plan (single ops apply to one parent)".into(),
            ));
        }
        apply_mutation(&parents[0], &op).map_err(|e| CliError::Usage(format!("mutation: {e}")))?
    };
    write_json(child_out, &child)?;
    if let Some(p) = diff_out {
        write_json(p, &diff)?;
    }
    let report = validate_composition(&child);
    w(
        out,
        format!(
            "child `{}` sha256:{} ({} parent(s)) -> {}",
            child.id,
            diff.child_digest,
            diff.parent_digests.len(),
            child_out.display()
        ),
    )?;
    w(
        out,
        format!(
            "  maps: {} preserved, {} added, {} removed, {} replaced; nodes +{} -{}; wires {} change(s); claims +{}",
            diff.preserved_maps.len(),
            diff.added_maps.len(),
            diff.removed_maps.len(),
            diff.replaced_maps.len(),
            diff.added_nodes.len(),
            diff.removed_nodes.len(),
            diff.wire_changes.len(),
            diff.added_claims.len()
        ),
    )?;
    w(
        out,
        format!(
            "  assumptions: {} preserved, {} new, {} removed; domain changes: {}",
            diff.preserved_assumptions.len(),
            diff.new_assumptions.len(),
            diff.removed_assumptions.len(),
            diff.domain_changes.len()
        ),
    )?;
    w(
        out,
        format!(
            "  validation: {} ({} error(s), {} warning(s))",
            if report.ok { "ok" } else { "FAILED" },
            report.error_count,
            report.warning_count
        ),
    )?;
    Ok(report.ok)
}

/// `wireproof emit-lean <composition> --out <file.lean> [--manifest <lock.json>]`
pub fn emit_lean(
    path: &Path,
    lean_out: &Path,
    manifest_out: Option<&Path>,
    out: &mut dyn Write,
) -> Outcome {
    let comp: Composition = read_json(path)?;
    let emitted = emit(&comp).map_err(|e| CliError::Usage(e.to_string()))?;
    write_atomic(lean_out, emitted.source.as_bytes())?;
    if let Some(p) = manifest_out {
        write_json(p, &emitted.manifest)?;
    }
    w(
        out,
        format!(
            "emitted namespace {} with {} locked theorem(s) -> {} (lock sha256:{})",
            emitted.namespace,
            emitted.manifest.theorems.len(),
            lean_out.display(),
            emitted.manifest.digest()
        ),
    )?;
    Ok(true)
}

/// Arguments of `wireproof verify`.
#[derive(Debug, Clone)]
pub struct VerifyArgs {
    /// Composition JSON.
    pub composition: PathBuf,
    /// Lean file with proofs.
    pub lean_file: Option<PathBuf>,
    /// Use the mock verifier.
    pub mock_pass: bool,
    /// Lean binary.
    pub lean: Option<String>,
    /// Lake project.
    pub lake_project: Option<PathBuf>,
    /// Timeout.
    pub timeout_secs: u64,
    /// Certificate output.
    pub out: Option<PathBuf>,
    /// JSON output.
    pub json: bool,
}

/// `wireproof verify <composition> [--lean-file] [--mock-pass] [--json]`
pub fn verify(args: &VerifyArgs, out: &mut dyn Write) -> Outcome {
    let comp: Composition = read_json(&args.composition)?;
    let emitted = emit(&comp).map_err(|e| CliError::Usage(e.to_string()))?;
    let source = match &args.lean_file {
        Some(p) => crate::io::read_text(p)?,
        None => emitted.source.clone(),
    };
    let verifier: Box<dyn LeanVerifier> = if args.mock_pass {
        Box::new(MockLeanVerifier::always_pass())
    } else {
        let resolved_lean = resolve_lean_bin(args.lean.as_deref());
        let mut v = match (&args.lake_project, &resolved_lean) {
            (Some(dir), _) => SubprocessLeanVerifier::lake(dir),
            (None, Some(bin)) => SubprocessLeanVerifier::with_command(vec![bin.clone()], None),
            (None, None) => SubprocessLeanVerifier::lean(),
        };
        v.timeout = Duration::from_secs(args.timeout_secs);
        Box::new(v)
    };
    let cert = match verifier.verify(&source, &emitted.manifest) {
        Ok(c) => c,
        Err(LeanError::StatementLock(v)) => {
            if args.json {
                json_out(out, &v)?;
            } else {
                w(out, format!("REJECTED (Lean was not run): {v}"))?;
            }
            return Ok(false);
        }
        Err(e) => return Err(CliError::Usage(e.to_string())),
    };
    if let Some(p) = &args.out {
        write_json(p, &cert)?;
    }
    if args.json {
        json_out(out, &cert)?;
    } else {
        w(
            out,
            format!(
                "{} {} theorem(s) of `{}` [{}; {}] lock sha256:{}",
                if cert.passed { "VERIFIED" } else { "FAILED" },
                cert.theorems.len(),
                cert.composition_id,
                cert.verifier,
                cert.lean_version,
                cert.statement_lock_digest
            ),
        )?;
        for d in &cert.diagnostics {
            let sev = match d.severity {
                DiagnosticSeverity::Error => "error",
                DiagnosticSeverity::Warning => "warning",
                DiagnosticSeverity::Info => "info",
            };
            w(
                out,
                format!("  {}:{}: {sev}: {}", d.line, d.column, d.message),
            )?;
        }
        for (thm, axioms) in &cert.axioms {
            w(out, format!("  axioms {thm}: [{}]", axioms.join(", ")))?;
        }
    }
    Ok(cert.passed)
}

/// `wireproof test-numeric <spec> [--out] [--composition] [--json]`
pub fn test_numeric(
    spec_path: &Path,
    receipt_out: Option<&Path>,
    composition: Option<&Path>,
    json: bool,
    out: &mut dyn Write,
) -> Outcome {
    let spec: NumericCheckSpec = read_json(spec_path)?;
    if let Some(cp) = composition {
        let comp: Composition = read_json(cp)?;
        if comp.content_digest() != spec.composition_digest {
            return Err(CliError::Usage(format!(
                "spec `{}` is bound to composition sha256:{}, but {} has sha256:{}",
                spec.id,
                spec.composition_digest,
                cp.display(),
                comp.content_digest()
            )));
        }
    }
    let base = parent_dir(spec_path);
    let run = SubprocessRunner::default()
        .run(&spec, base)
        .map_err(|e| CliError::Usage(e.to_string()))?;
    let r = &run.receipt;
    if let Some(p) = receipt_out {
        write_json(p, r)?;
    }
    if json {
        json_out(out, r)?;
    } else {
        w(
            out,
            format!(
                "{} check `{}` in {} ms (spec sha256:{})",
                if r.passed { "PASSED" } else { "FAILED" },
                r.check_id,
                r.elapsed_ms,
                r.spec_digest
            ),
        )?;
        if let Some(f) = &r.failure {
            w(out, format!("  failure: {f}"))?;
        }
        for m in &r.metrics {
            let err = m
                .rel_error
                .map(|e| format!(" rel_err={e:.3e}"))
                .unwrap_or_default();
            w(
                out,
                format!(
                    "  {} {:<28} observed={}{err}  {}",
                    if m.passed { "ok  " } else { "FAIL" },
                    m.metric,
                    m.observed_raw,
                    m.reason
                ),
            )?;
        }
    }
    Ok(r.passed)
}

/// `wireproof draw <composition> [--diff] --out <svg>`
pub fn draw(path: &Path, diff: Option<&Path>, svg_out: &Path, out: &mut dyn Write) -> Outcome {
    let comp: Composition = read_json(path)?;
    let diff: Option<MutationDiff> = diff.map(read_json).transpose()?;
    if let Some(d) = &diff {
        if d.child_digest != comp.content_digest() {
            return Err(CliError::Usage(
                "the diff's child digest does not match this composition".into(),
            ));
        }
    }
    let svg = render_svg(&comp, diff.as_ref());
    write_atomic(svg_out, svg.as_bytes())?;
    w(
        out,
        format!("wrote {} ({} bytes)", svg_out.display(), svg.len()),
    )?;
    Ok(true)
}

/// `wireproof bench-faults <composition> [--json]`
pub fn bench_faults(path: &Path, json: bool, out: &mut dyn Write) -> Outcome {
    let comp: Composition = read_json(path)?;
    let r = run_fault_benchmark(&comp);
    if json {
        json_out(out, &r)?;
    } else {
        w(
            out,
            format!(
                "fault detection {}/{} ({:.0}%), false positives {:.0}% -> {}",
                r.detected,
                r.total_faults,
                r.detection_rate * 100.0,
                r.false_positive_rate * 100.0,
                if r.meets_target {
                    "meets target"
                } else {
                    "BELOW TARGET"
                }
            ),
        )?;
        for f in &r.faults {
            let mark = match (f.applicable, f.detected) {
                (false, _) => "n/a ",
                (true, true) => "ok  ",
                (true, false) => "MISS",
            };
            w(out, format!("  {mark} {:?}: {}", f.kind, f.description))?;
        }
        w(
            out,
            format!(
                "  equivalent rewrite: {} ({})",
                if r.equivalent_rewrite.passed_validation {
                    "accepted"
                } else {
                    "REJECTED"
                },
                r.equivalent_rewrite.description
            ),
        )?;
    }
    Ok(r.meets_target)
}

/// Arguments of `wireproof run`.
#[derive(Debug, Clone)]
pub struct RunArgs {
    /// workflow.toml.
    pub workflow: PathBuf,
    /// Resume.
    pub resume: bool,
    /// Mock Lean.
    pub mock_lean: bool,
    /// Run directory.
    pub run_dir: Option<PathBuf>,
    /// Stop after.
    pub until: Option<Stage>,
    /// Lean binary override.
    pub lean: Option<String>,
    /// JSON output.
    pub json: bool,
}

/// `wireproof run <workflow.toml> [--resume] [--mock-lean]`
pub fn run(args: &RunArgs, out: &mut dyn Write, log: &mut dyn Write) -> Outcome {
    let wf = Workflow::load(&args.workflow)?;
    let base = parent_dir(&args.workflow);
    let run_dir = args
        .run_dir
        .clone()
        .unwrap_or_else(|| base.join(".wireproof").join(&wf.name));

    let mock = MockLeanVerifier::always_pass();
    let subprocess;
    let (verifier, verifier_label): (&dyn LeanVerifier, String) = if args.mock_lean {
        (&mock, "mock".into())
    } else {
        let mut command = wf.lean.command.clone();
        if let Some(bin) = &args.lean {
            // Explicit `--lean` overrides the program.
            if command.len() == 1 {
                command[0] = bin.clone();
            } else {
                command = vec![bin.clone()];
            }
        } else if command.len() == 1 && command[0] == "lean" {
            if let Some(bin) = resolve_lean_bin(None) {
                command[0] = bin;
            }
        }
        let label = format!("subprocess:{}", command.join(" "));
        let mut v = SubprocessLeanVerifier::with_command(
            command,
            wf.lean
                .project_dir
                .as_ref()
                .map(|d| crate::workflow::resolve(base, d)),
        );
        v.timeout = Duration::from_secs(wf.lean.timeout_secs);
        subprocess = v;
        (&subprocess, label)
    };
    let client = match &wf.repair {
        Some(r) => Some(
            OpenAiCompatClient::new(r.llm.clone())
                .map_err(|e| CliError::Usage(format!("workflow.toml [repair.llm]: {e}")))?,
        ),
        None => None,
    };
    let runner = SubprocessRunner::default();
    let services = Services {
        verifier,
        verifier_label,
        llm: client.as_ref().map(|c| c as &dyn LlmClient),
        runner: &runner,
        runner_label: "subprocess".into(),
    };
    let options = RunOptions {
        resume: args.resume,
        until: args.until,
    };
    let state = run_workflow(&args.workflow, &run_dir, &services, &options, log)
        .map_err(|e| CliError::Usage(e.to_string()))?;
    if args.json {
        json_out(out, &state)?;
    } else {
        let status = match &state.status {
            RunStatus::Completed => "COMPLETED".to_string(),
            RunStatus::InProgress => format!("PAUSED after `{}`", state.stage.name()),
            RunStatus::Failed {
                stage,
                reason,
                transient,
            } => format!(
                "FAILED at `{}` ({}): {reason}",
                stage.name(),
                if *transient {
                    "transient, resumable"
                } else {
                    "final verdict"
                }
            ),
        };
        w(out, format!("run `{}`: {status}", state.workflow))?;
        w(out, format!("  run dir: {}", run_dir.display()))?;
        if let Some(d) = &state.composition_digest {
            w(out, format!("  composition sha256:{d}"))?;
        }
        for v in &state.verdicts {
            w(
                out,
                format!(
                    "  {} {:<16} {}",
                    if v.passed { "PASS" } else { "FAIL" },
                    v.stage.name(),
                    v.summary
                ),
            )?;
        }
        for (name, a) in &state.artifacts {
            w(
                out,
                format!("  artifact {name:<16} {} sha256:{}", a.path, a.sha256),
            )?;
        }
    }
    Ok(!matches!(state.status, RunStatus::Failed { .. }))
}
