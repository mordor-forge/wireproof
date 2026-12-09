//! `wireproof` binary entry point.

use std::path::PathBuf;
use std::process::ExitCode;

use clap::{Parser, Subcommand};
use wireproof_cli::commands::{self, ArtifactKind, LlmArgs};
use wireproof_cli::pipeline::Stage;

/// Deterministic compositional verification of typed law-map graphs.
#[derive(Debug, Parser)]
#[command(name = "wireproof", version, about)]
struct Cli {
    #[command(subcommand)]
    command: Command,
}

#[derive(Debug, Subcommand)]
enum Command {
    /// Create a registry directory (index, objects, maps/, compositions/, mutations/).
    Init {
        /// Directory to initialize.
        dir: PathBuf,
    },
    /// Report which external tools (lean, lake, python3) are available.
    Doctor {
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
        /// Lean binary to probe instead of `lean` on PATH.
        #[arg(long)]
        lean: Option<String>,
    },
    /// Extract law maps from a document through an LLM, then validate them.
    Extract {
        /// Document (UTF-8 text, or any format `--ingest-cmd` can read).
        document: PathBuf,
        /// Extraction command; an argument (never the program) holds `{input}`.
        /// Takes every following argument up to a literal `;` or the end.
        #[arg(
            long,
            num_args = 1..,
            allow_hyphen_values = true,
            value_terminator = ";",
            value_name = "ARG"
        )]
        ingest_cmd: Vec<String>,
        /// OpenAI-compatible endpoint, e.g. http://127.0.0.1:8080/v1.
        #[arg(long)]
        base_url: String,
        /// Model name.
        #[arg(long)]
        model: String,
        /// Environment variable holding the API key (there is no flag for the key).
        #[arg(long)]
        api_key_env: Option<String>,
        /// Per-request timeout in seconds.
        #[arg(long, default_value_t = 60)]
        timeout_secs: u64,
        /// Retries after a transient endpoint failure.
        #[arg(long, default_value_t = 2)]
        max_retries: u32,
        /// Characters of document text sent to the model.
        #[arg(long, default_value_t = 100_000)]
        max_chars: usize,
        /// Write each accepted map to <DIR>/<id>.json.
        #[arg(long)]
        out_dir: Option<PathBuf>,
        /// Store each accepted map in this content-addressed registry.
        #[arg(long)]
        registry: Option<PathBuf>,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Validate law maps / compositions and store them in a registry, or verify it.
    Register {
        /// Registry directory (created when artifacts are given).
        registry_dir: PathBuf,
        /// Law map or composition JSON files.
        artifacts: Vec<PathBuf>,
        /// What the files hold.
        #[arg(long, value_enum, default_value_t = ArtifactKind::Auto)]
        kind: ArtifactKind,
        /// Re-hash every stored object first; exit 1 on corruption or tampering.
        #[arg(long)]
        verify: bool,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Statically validate a composition (dimensions, domains, wiring).
    Validate {
        /// Composition JSON.
        composition: PathBuf,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Rank feasible connections among the law maps of a registry directory.
    RankConnections {
        /// Registry directory (content-addressed and/or maps/, compositions/).
        registry_dir: PathBuf,
        /// Keep only the best N candidates.
        #[arg(long)]
        top: Option<usize>,
        /// Treat these map ids as certified (in addition to registry certificates).
        #[arg(long = "certified")]
        certified: Vec<String>,
        /// Keep only pairs whose producer and consumer declare distinct `domain_tag` labels.
        #[arg(long)]
        cross_domain_only: bool,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Apply a mutation plan (or single op) and write the child and its exact diff.
    Mutate {
        /// Parent composition JSON.
        parent: PathBuf,
        /// Mutation plan or single mutation op JSON.
        #[arg(long)]
        op: PathBuf,
        /// Child composition output.
        #[arg(long)]
        out: PathBuf,
        /// Diff output.
        #[arg(long)]
        diff_out: Option<PathBuf>,
        /// Additional parents merged before a plan is applied.
        #[arg(long = "with")]
        with: Vec<PathBuf>,
    },
    /// Emit the Lean 4 module and its statement-lock manifest.
    EmitLean {
        /// Composition JSON.
        composition: PathBuf,
        /// Lean output file.
        #[arg(long)]
        out: PathBuf,
        /// Statement-lock manifest output.
        #[arg(long)]
        manifest: Option<PathBuf>,
    },
    /// Check proofs: statement lock first, then Lean (or the mock).
    Verify {
        /// Composition JSON (defines the locked statements).
        composition: PathBuf,
        /// Lean file with proofs (defaults to the emitted module).
        #[arg(long)]
        lean_file: Option<PathBuf>,
        /// Use the offline mock verifier (the statement lock is still enforced).
        #[arg(long)]
        mock_pass: bool,
        /// Lean binary (default `lean` on PATH).
        #[arg(long)]
        lean: Option<String>,
        /// Run `lake env lean` inside this Lake project instead.
        #[arg(long)]
        lake_project: Option<PathBuf>,
        /// Lean timeout in seconds.
        #[arg(long, default_value_t = 300)]
        timeout_secs: u64,
        /// Write the proof certificate here.
        #[arg(long)]
        out: Option<PathBuf>,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Repair failing proofs with an LLM under the statement lock.
    Repair {
        /// Composition JSON (defines the locked statements).
        composition: PathBuf,
        /// Lean file to repair (defaults to the emitted module).
        #[arg(long)]
        lean_file: Option<PathBuf>,
        /// Verified Lean output (written only when it passes).
        #[arg(long)]
        out: PathBuf,
        /// Repair trace output (every prompt digest, response and verdict).
        #[arg(long)]
        trace_out: Option<PathBuf>,
        /// Repair rounds.
        #[arg(long, default_value_t = 3, value_parser = clap::value_parser!(u32).range(1..=10))]
        max_attempts: u32,
        /// Offline mock verifier: the first theorem fails once, then all pass
        /// (the statement lock is still enforced).
        #[arg(long)]
        mock_fail_then_pass: bool,
        /// Lean binary (default `lean` on PATH).
        #[arg(long)]
        lean: Option<String>,
        /// Run `lake env lean` inside this Lake project instead.
        #[arg(long)]
        lake_project: Option<PathBuf>,
        /// Lean timeout in seconds.
        #[arg(long, default_value_t = 300)]
        timeout_secs: u64,
        /// OpenAI-compatible endpoint, e.g. http://127.0.0.1:8080/v1.
        #[arg(long)]
        base_url: String,
        /// Model name.
        #[arg(long)]
        model: String,
        /// Environment variable holding the API key (there is no flag for the key).
        #[arg(long)]
        api_key_env: Option<String>,
        /// Per-request LLM timeout in seconds.
        #[arg(long, default_value_t = 60)]
        llm_timeout_secs: u64,
        /// Retries after a transient endpoint failure.
        #[arg(long, default_value_t = 2)]
        max_retries: u32,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Run a numeric check in the sandbox and grade it.
    TestNumeric {
        /// Check spec JSON.
        spec: PathBuf,
        /// Write the receipt here.
        #[arg(long)]
        out: Option<PathBuf>,
        /// Require the spec to be bound to this composition.
        #[arg(long)]
        composition: Option<PathBuf>,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Render a deterministic SVG string diagram.
    Draw {
        /// Composition JSON.
        composition: PathBuf,
        /// Mutation diff to highlight.
        #[arg(long)]
        diff: Option<PathBuf>,
        /// SVG output.
        #[arg(long)]
        out: PathBuf,
    },
    /// Measure validator fault detection on injected faults.
    BenchFaults {
        /// Composition JSON.
        composition: PathBuf,
        /// Machine-readable output.
        #[arg(long)]
        json: bool,
    },
    /// Run (or resume) a checkpointed workflow.
    Run {
        /// workflow.toml.
        workflow: PathBuf,
        /// Continue the run recorded in the run directory.
        #[arg(long)]
        resume: bool,
        /// Use the offline mock Lean verifier (statement lock still enforced).
        #[arg(long)]
        mock_lean: bool,
        /// Run directory (default: <workflow dir>/.wireproof/<name>).
        #[arg(long)]
        run_dir: Option<PathBuf>,
        /// Stop after this stage.
        #[arg(long, value_enum)]
        until: Option<Stage>,
        /// Lean binary overriding the workflow's command program.
        #[arg(long)]
        lean: Option<String>,
        /// Print the final run state as JSON.
        #[arg(long)]
        json: bool,
    },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let mut out = std::io::stdout().lock();
    let mut err = std::io::stderr().lock();
    let result = match cli.command {
        Command::Init { dir } => commands::init(&dir, &mut out),
        Command::Doctor { json, lean } => commands::doctor(json, lean.as_deref(), &mut out),
        Command::Validate { composition, json } => commands::validate(&composition, json, &mut out),
        Command::RankConnections {
            registry_dir,
            top,
            certified,
            cross_domain_only,
            json,
        } => commands::rank_connections(
            &registry_dir,
            top,
            &certified,
            cross_domain_only,
            json,
            &mut out,
        ),
        Command::Mutate {
            parent,
            op,
            out: child,
            diff_out,
            with,
        } => commands::mutate(&parent, &with, &op, &child, diff_out.as_deref(), &mut out),
        Command::EmitLean {
            composition,
            out: lean_out,
            manifest,
        } => commands::emit_lean(&composition, &lean_out, manifest.as_deref(), &mut out),
        Command::Verify {
            composition,
            lean_file,
            mock_pass,
            lean,
            lake_project,
            timeout_secs,
            out: cert_out,
            json,
        } => commands::verify(
            &commands::VerifyArgs {
                composition,
                lean_file,
                mock_pass,
                lean,
                lake_project,
                timeout_secs,
                out: cert_out,
                json,
            },
            &mut out,
        ),
        Command::TestNumeric {
            spec,
            out: receipt_out,
            composition,
            json,
        } => commands::test_numeric(
            &spec,
            receipt_out.as_deref(),
            composition.as_deref(),
            json,
            &mut out,
        ),
        Command::Draw {
            composition,
            diff,
            out: svg,
        } => commands::draw(&composition, diff.as_deref(), &svg, &mut out),
        Command::BenchFaults { composition, json } => {
            commands::bench_faults(&composition, json, &mut out)
        }
        Command::Run {
            workflow,
            resume,
            mock_lean,
            run_dir,
            until,
            lean,
            json,
        } => commands::run(
            &commands::RunArgs {
                workflow,
                resume,
                mock_lean,
                run_dir,
                until,
                lean,
                json,
            },
            &mut out,
            &mut err,
        ),
        Command::Extract {
            document,
            ingest_cmd,
            base_url,
            model,
            api_key_env,
            timeout_secs,
            max_retries,
            max_chars,
            out_dir,
            registry,
            json,
        } => commands::extract(
            &commands::ExtractArgs {
                document,
                ingest_cmd,
                llm: LlmArgs {
                    base_url,
                    model,
                    api_key_env,
                    timeout_secs,
                    max_retries,
                },
                max_chars,
                out_dir,
                registry,
                json,
            },
            &mut out,
        ),
        Command::Register {
            registry_dir,
            artifacts,
            kind,
            verify,
            json,
        } => commands::register(&registry_dir, &artifacts, kind, verify, json, &mut out),
        Command::Repair {
            composition,
            lean_file,
            out: lean_out,
            trace_out,
            max_attempts,
            mock_fail_then_pass,
            lean,
            lake_project,
            timeout_secs,
            base_url,
            model,
            api_key_env,
            llm_timeout_secs,
            max_retries,
            json,
        } => commands::repair(
            &commands::RepairArgs {
                composition,
                lean_file,
                out: lean_out,
                trace_out,
                max_attempts,
                mock_fail_then_pass,
                lean,
                lake_project,
                timeout_secs,
                llm: LlmArgs {
                    base_url,
                    model,
                    api_key_env,
                    timeout_secs: llm_timeout_secs,
                    max_retries,
                },
                json,
            },
            &mut out,
        ),
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            use std::io::Write as _;
            let _ = writeln!(err, "error: {e}");
            ExitCode::from(2)
        }
    }
}
