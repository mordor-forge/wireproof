# `wireproof` Engineering Specification

Version: `0.1.0`  
Stack: **Rust (Edition 2024 / Cargo workspace)** + **Lean 4** (external formal verification kernel)  
Status: Implementation Target

---

## 1. Objective & Design Principles

`wireproof` is a deterministic systems framework for constructing, composing, mutating, formally verifying (via Lean 4), and numerically checking typed mathematical and physical system models.

Core engineering invariants:
1. **Deterministic core, pluggable intelligence:** All graph typing, dimensional analysis, domain compatibility checks, mutation diffing, statement hashing, SVG rendering, registry storage, and numerical pass/fail grading execute in deterministic Rust with zero LLM involvement.
2. **Zero vendor or tool lock-in:** No hardcoded LLM SDK, model name, PDF parser, or notebook runtime. Document ingestion, LLM completions, Lean 4 execution, and numerical solvers sit behind explicit Rust traits with hermetic offline test mocks.
3. **Statement-locked formal verification:** Lean 4 is the source of truth for behavioral/domain proofs. Proof-repair loops may revise tactic proof bodies only; the verifier hashes normalized theorem statements and rejects any mutation of signatures, hypotheses, or conclusions, as well as any `sorry` / `admit` / `axiom` / `unsafe` bypass.
4. **Non-corruptible supervision:** The workflow state machine checkpoints progress, retries transient I/O or tool failures, and resumes crashed runs, but has zero code path to alter verifier logic, pass criteria, or recorded outcomes.
5. **Offline-first CI:** `cargo test --workspace` MUST pass 100% offline with zero network calls and zero requirement that `lean`/`lake` be installed on the host. Live Lean 4 tests live behind `#[ignore]` and `wireproof doctor`.

---

## 2. Workspace Layout

Create a Cargo workspace at the repository root with six crates:

```text
wireproof/
  Cargo.toml                    # workspace manifest, shared lints & deps
  crates/
    wireproof-si/               # zero-dependency SI exponent algebra on exact scalar kernels (optional Anneal proof in anneal/)
    wireproof-core/             # data model, dimensions, domains, compat ranker, mutations, fault bench, SVG, registry
    wireproof-lean/             # Lean 4 codegen, statement-lock parser/hasher, verifier trait, subprocess driver, repair loop
    wireproof-llm/              # DocumentIngestor trait, OpenAI-compatible HTTP client, structured JSON extraction, mocks
    wireproof-runner/           # Sandboxed numerical check runner, frozen pass-criteria grader, signed receipts
    wireproof-cli/              # `wireproof` binary, checkpointed state-machine orchestrator, subcommands
  examples/
    thermal_beam/               # Complete cleanroom worked example (2 parents, coupled mutation, Lean, numeric check, SVG)
  docs/
    SPEC.md                     # This specification
```

Keep external crate dependencies lean and well-audited (e.g., `serde`, `serde_json`, `sha2`, `clap`, `thiserror`, `toml`, `ureq` or minimal HTTP client, `tempfile` for dev-dependencies). Avoid heavy async runtimes unless genuinely needed; synchronous Rust with explicit timeouts keeps the orchestration core simple, predictable, and fast to compile.

---

## 3. Core Domain Model (`wireproof-core`)

### 3.1 Dimensions & Units (`dimension.rs`)
Represent physical dimensions as exact integer SI base exponents:
- `Dimension { mass: i8, length: i8, time: i8, current: i8, temperature: i8, amount: i8, luminosity: i8, custom: Option<String> }`
- Provide constructors (`Dimension::dimensionless()`, `length()`, `force()`, `pressure()`, `temperature()`, `thermal_conductivity()`, `flexural_rigidity()`, etc.) and checked algebraic operations (`mul`, `div`, `pow`, `is_compatible`).

### 3.2 Admissible Domains (`domain.rs`)
Represent admissible numeric/logical domains for ports and assumptions:
- `DomainBound`:
  - `Real` (unbounded)
  - `Positive` (`> 0`)
  - `NonNegative` (`>= 0`)
  - `Interval { min: Option<f64>, max: Option<f64>, min_inclusive: bool, max_inclusive: bool }`
  - `DiscreteSet(Vec<String>)`
  - `Predicate(String)` (named symbolic constraint)
- Implement exact interval arithmetic & compatibility classification:
  - `DomainCompat`: `GuaranteedSubset`, `PartialOverlap { guard_required: String }`, `Disjoint`, `SymbolicMatch`, `SymbolicUnknown`.
  - Guarantee reflexivity, symmetry of `Disjoint`, and exact boundary handling (`min_inclusive` / `max_inclusive`, NaN rejection).

### 3.3 Maps, Wires & Compositions (`graph.rs`)
- `Port`: `{ name, symbol, dimension, domain, unit_label, description }`
- `Assumption`: `{ id, expression, description }`
- `LawMap`: `{ id, version, name, inputs: Vec<Port>, outputs: Vec<Port>, assumptions: Vec<Assumption>, equation: String, lean_expr: Option<String>, provenance: Option<SourceRef> }`
- `NodeInstance`: `{ instance_id, map_id, label }`
- `Wire`: `{ from_node, from_port, to_node, to_port, scale: Option<f64> }`
- `Claim`: `{ id, name, statement_lean, description, required_assumptions: Vec<String> }`
- `Composition`: `{ id, name, nodes: Vec<NodeInstance>, maps: BTreeMap<String, LawMap>, wires: Vec<Wire>, boundary_inputs, boundary_outputs, claims: Vec<Claim>, parent_ids: Vec<String> }`
- Canonical serialization + `content_digest() -> String` (SHA-256 hex over deterministic JSON with sorted keys).
- Static validator `validate_composition(&Composition) -> ValidationReport`:
  - Unique node/port IDs, valid wire endpoints, no dangling required inputs (unless exposed as boundary input), DAG cycle detection (unless explicitly marked as an allowed bounded feedback edge), dimensional match on every wire, domain admissibility on every wire, no NaN/Inf bounds.

### 3.4 Interface & Domain Compatibility Ranker (`compat.rs`)
Given a registry of `LawMap` components:
- Enumerate candidate directed connections `(src_map.out_port -> dst_map.in_port)`.
- Score and rank candidates using **typed interface + domain compatibility** (`Dimension` match + `DomainCompat` + assumption non-contradiction) vs a naive untyped connectivity baseline.
- Provide `CompatibilityReport` including:
  - ranked feasible connections;
  - pruning efficiency metric (`1.0 - feasible_checked / total_untyped_pairs`);
  - **proof-reuse closure**: count of certified 1-map laws vs certified 2-map chains whose interfaces compose with `GuaranteedSubset` domain compatibility.

### 3.5 Structural Mutation & Fault-Detection Engine (`mutation.rs`, `fault_bench.rs`)
- `MutationOp` enum:
  - `AddNode { node, map }`
  - `RemoveNode { instance_id }`
  - `ReplaceMap { instance_id, new_map }`
  - `Rewire { remove: Option<Wire>, add: Wire }`
  - `SpliceNode { existing_wire: Wire, node, map, in_port, out_port }`
  - `UpdateDomain { map_id, port_name, new_domain }`
  - `AddClaim(Claim)`
- `apply_mutation(&Composition, &MutationOp) -> Result<(Composition, MutationDiff), CoreError>`
  - `MutationDiff` explicitly reports: `preserved_maps`, `added_maps`, `removed_maps`, `replaced_maps`, `preserved_assumptions`, `new_assumptions`, `domain_changes`, `wire_changes`, and `parent_digests`.
- `run_fault_benchmark(&Composition) -> FaultBenchReport`:
  - Tests 1 equivalent rewrite (e.g., node rename / wire re-order — MUST pass validation) and a deterministic suite of injected single faults:
    1. Dimension mismatch on wire
    2. Disjoint domain mismatch on wire
    3. Dangling port reference
    4. Missing required input wire
    5. Duplicate node instance ID
    6. Undeclared cycle
    7. NaN/inverted domain interval
  - Reports exact detection rate (`detected / total_faults`, acceptance target: `100%` fault detection and `0%` false positives on equivalent rewrite).

### 3.6 Deterministic SVG String-Diagram Renderer (`diagram.rs`)
- Pure Rust SVG emitter (`render_svg(&Composition, Option<&MutationDiff>) -> String`).
- Clean topological layering (Sugiyama/Kahn layer assignment), typed port anchors on left (inputs) and right (outputs), curved Bezier wires with symbol/unit labels, distinct styling for preserved vs added/modified nodes when `MutationDiff` is supplied, deterministic output (byte-identical across runs), zero external fonts/CDNs.

### 3.7 Content-Addressed Registry (`registry.rs`)
- Append-only registry stored in a directory (`index.jsonl` + `objects/<sha256>.json`).
- Supports storing and querying `LawMap`, `Composition`, `ProofCertificate`, and `NumericCheckReceipt` with digest verification on read (detects corrupted or tampered blobs).

---

## 4. Formal Verification Kernel (`wireproof-lean`)

### 4.1 Lean 4 Module Emitter (`emit.rs`)
- Generates clean, human-readable Lean 4 source files (`.lean`) from a `Composition`:
  - Header comment with composition ID & SHA-256 digest.
  - Typed structures/definitions for node maps, domain predicates, and composition equations.
  - One `theorem <claim_id> ... : <prop> := by ...` block per `Claim`.
  - Emits a companion `StatementLockManifest` mapping each theorem name to its normalized declaration SHA-256.

### 4.2 Statement-Lock Guard (`statement_lock.rs`) — HARD SECURITY BOUNDARY
- Extracts every `theorem` / `lemma` declaration header (from keyword through `: <type>` up to `:=`) after stripping Lean line (`--`) and nested block (`/- ... -/`) comments and normalizing whitespace.
- Scans the entire file for banned escape hatches outside comments/strings: `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, `extern`.
- Rejects any string literal containing `{`: interpolated strings (`s!"…{e}…"`, `dbg_trace "…{e}…"`) embed code that a string-skipping scan would miss.
- `verify_statement_lock(expected: &StatementLockManifest, candidate_lean: &str) -> Result<(), LockViolation>`:
  - Fails hard if any expected theorem is missing, renamed, modified in type/hypotheses, or if any banned token is present.

### 4.3 Verifier Trait & Subprocess Driver (`verifier.rs`)
- `pub trait LeanVerifier`: `fn verify(&self, source: &str, manifest: &StatementLockManifest) -> Result<ProofCertificate, LeanError>`
- `SubprocessLeanVerifier`:
  1. Runs `verify_statement_lock` FIRST (never even invokes Lean on a tampered file).
  2. Writes source to a scratch file inside a configured Lean project (or temp dir) and invokes `lake env lean` (or `lean`) with explicit timeout.
  3. Parses Lean compiler diagnostics (`file:line:col: error|warning: msg`).
  4. Returns immutable `ProofCertificate { composition_digest, statement_lock_digest, lean_version, passed, diagnostics, elapsed_ms, verified_at_utc }`.
- `MockLeanVerifier`: deterministic test double for offline tests (always-pass, scripted-sequence, diagnostic injection).

### 4.4 Bounded Proof-Repair Loop (`repair.rs`)
- Given a failed `ProofCertificate`, constructs a constrained repair prompt containing ONLY the failing theorem + compiler diagnostics.
- Accepts a replacement tactic proof body from `LlmClient`, splices ONLY inside the theorem's `:= by` body, runs `verify_statement_lock` BEFORE re-running `LeanVerifier`, and bounds retries (`max_attempts`, default `3`).
- Records every attempt (including rejected tamper attempts) in a structured `RepairTrace`.

---

## 5. Provider-Agnostic Ingestion & LLM Adapters (`wireproof-llm`)

### 5.1 Document Ingestion (`ingest.rs`)
- `pub trait DocumentIngestor`: `fn extract(&self, path: &Path) -> Result<DocumentText, IngestError>`
- `PlainTextIngestor`: reads UTF-8 text/Markdown directly.
- `CommandIngestor`: executes a user-configured argv command template (e.g., `["pdftotext", "{input}", "-"]` or any extractor) with explicit timeout and byte cap. No extractor binary is hardcoded.

### 5.2 OpenAI-Compatible LLM Client (`client.rs`)
- `pub trait LlmClient`: `fn complete(&self, req: &CompletionRequest) -> Result<CompletionResponse, LlmError>`
- `OpenAiCompatConfig`: `{ base_url, model, api_key_env, timeout_secs, max_retries, temperature }`.
  - Reads the API key ONLY from `std::env::var(&api_key_env)` at call time; never serializes secrets or prints them in `Debug`/logs (custom `Debug` impl redacting credentials).
  - Supports keyless local endpoints (e.g., `http://127.0.0.1:8888/v1`) when `api_key_env` is empty/unset.
- `ScriptedMockClient`: deterministic queued responses for offline end-to-end tests.

---

## 6. Sandboxed Numerical Check Runner (`wireproof-runner`)

- `NumericCheckSpec`:
  - `{ id, composition_digest, command: Vec<String>, timeout_secs, max_output_bytes, expectations: Vec<MetricExpectation> }`
  - `MetricExpectation`: `{ metric, expected, rel_tol, abs_tol, min_bound, max_bound }`
- `SubprocessRunner`:
  - Runs `command` inside an isolated temporary directory (`env_clear()` + minimal safe `PATH` only — never forwards host secrets!).
  - Enforces hard timeout (`timeout_secs`) and stdout/stderr size caps.
  - Parses JSON object `{"metrics": {"<name>": <f64>, ...}}` from stdout.
  - Grades every `MetricExpectation` deterministically in Rust (rejecting `NaN`, `Inf`, missing metrics, or out-of-tolerance values).
  - Emits content-addressed `NumericCheckReceipt` with `spec_digest`, `passed`, per-metric error table, and `elapsed_ms`.

---

## 7. Checkpointed Workflow & CLI (`wireproof-cli`)

### 7.1 Deterministic State Machine (`pipeline.rs`)
Stages: `Pending -> Validated -> LeanEmitted -> LeanVerified -> NumericVerified -> Registered` (or `Failed { stage, reason }`).
- Persists `run_state.json` atomically (`write temp + rename`) after every transition.
- `resume` continues cleanly from the last completed stage without re-running already-certified steps whose digests still match.
- **No self-modifying supervisor:** Retry budgets and crash recovery are pure state-machine transitions; no code path can edit Rust/Lean/spec files or relax pass tolerances.

### 7.2 CLI Subcommands
Implement all 14 subcommands via `clap`, listed in pipeline order. Together they expose every library crate. Exit codes: `0` passed, `1` failing verdict, `2` usage, I/O or endpoint error.
1. `wireproof init <dir>`
2. `wireproof doctor [--json] [--lean <bin>]`
3. `wireproof extract <document> --base-url <url> --model <name> [--api-key-env <VAR>] [--timeout-secs N] [--max-retries N] [--max-chars N] [--out-dir <dir>] [--registry <dir>] [--json] [--ingest-cmd <ARG>... [;]]`
4. `wireproof register <registry_dir> [artifact.json...] [--kind auto|map|composition] [--verify] [--json]`
5. `wireproof validate <composition.json> [--json]`
6. `wireproof rank-connections <registry_dir> [--top N] [--certified <map_id>]... [--json]`
7. `wireproof mutate <parent.json> --op <mutation.json> --out <child.json> [--diff-out <diff.json>] [--with <parent.json>]...`
8. `wireproof emit-lean <composition.json> --out <file.lean> [--manifest <lock.json>]`
9. `wireproof verify <composition.json> [--lean-file <file.lean>] [--mock-pass | --lean <bin> | --lake-project <dir>] [--timeout-secs N] [--out <cert.json>] [--json]`
10. `wireproof repair <composition.json> --out <file.lean> --base-url <url> --model <name> [--lean-file <file.lean>] [--trace-out <trace.json>] [--max-attempts 1..=10] [--mock-fail-then-pass | --lean <bin> | --lake-project <dir>] [--timeout-secs N] [--api-key-env <VAR>] [--llm-timeout-secs N] [--max-retries N] [--json]`
11. `wireproof test-numeric <spec.json> [--out <receipt.json>] [--composition <composition.json>] [--json]`
12. `wireproof draw <composition.json> [--diff <diff.json>] --out <diagram.svg>`
13. `wireproof bench-faults <composition.json> [--json]`
14. `wireproof run <workflow.toml> [--resume] [--mock-lean] [--run-dir <dir>] [--until <stage>] [--lean <bin>] [--json]`

Rules for the three library-facing commands:
- **Endpoint secrets:** `extract` and `repair` accept no flag carrying an API key, so a key never shows up in `ps` output or shell history. The key is read at call time from the variable named by `--api-key-env`. Errors name that variable but never print its value. URLs carrying credentials or query strings are rejected.
- **`extract`:**
  - `--ingest-cmd` takes the argv of a `CommandIngestor`. The template must put `{input}` in an argument, never in `argv[0]`. The command runs under a timeout and an output cap, and the document is hashed before and after the run. Without the flag, the `PlainTextIngestor` reads the document under a size cap.
  - A candidate is accepted only if it passes `extract_law_maps`, then `validate_law_map`, and has an id usable as a file name (`[A-Za-z0-9_][A-Za-z0-9_.-]*`, at most 128 bytes).
  - Accepted maps are written atomically to `<out-dir>/<id>.json`, stored in `--registry`, or both.
  - Exit `0` when at least one map is accepted, `1` when the model answered but no map passed validation.
- **`register`:**
  - Every file is parsed and validated before any file is stored. One invalid file means nothing is stored, and the command exits `1`.
  - With `--verify`, every stored object is re-hashed first. A corrupt or tampered blob makes the command exit `1` without storing anything.
- **`repair`:**
  - Runs `repair_proofs`. The statement lock is checked on the starting file and on every candidate before any verifier call.
  - A reply that breaks the lock ends the run as `aborted_on_tamper` (exit `1`) without running Lean. Examples: `sorry`, `axiom`, `s!"…"`, or a smuggled declaration.
  - `--out` is written atomically, and only when the result verifies. `--trace-out` always records the `RepairTrace`.

---

## 8. Worked Cleanroom Example (`examples/thermal_beam/`)

Build a complete, realistic mechanical/thermal engineering example proving every crate end-to-end:
- **Parent A (`thermal_expansion`):** Steady-state 1D temperature rise $\Delta T \in [0, 400]\,\text{K}$ → thermal strain $\varepsilon_{\text{th}} = \alpha \Delta T$ (dimensionless, $\alpha > 0$).
- **Parent B (`beam_flexure`):** Elastic modulus $E > 0$ (Pa) + section inertia $I > 0$ ($\text{m}^4$) → flexural rigidity $D = E I$ ($\text{N}\cdot\text{m}^2$) and tip deflection $\delta = F L^3 / (3 D)$.
- **Coupled Mutation (`thermal_stiffened_beam`):** Splices a temperature-dependent modulus/geometry coupling map linking thermal strain $\varepsilon_{\text{th}}$ into effective rigidity $D_{\text{eff}} = D_0 (1 + k \varepsilon_{\text{th}})$, with explicit domain bounds ensuring $1 + k \varepsilon_{\text{th}} > 0$ and a formal Lean 4 claim proving positivity & monotonicity of the stiffness ratio $D_{\text{eff}} / D_0 \ge 1$ under admissible inputs!
- Include:
  - `examples/thermal_beam/registry/` (JSON maps + compositions + mutation op)
  - `examples/thermal_beam/coupled_beam.lean` (real valid Lean 4 syntax, `0` `sorry`s, statement-lock verified)
  - `examples/thermal_beam/check_spec.json` + deterministic numerical solver script (stdlib Python or compiled check) verifying analytical vs discrete finite-difference stiffness ratio within `< 1%` relative error
  - `examples/thermal_beam/workflow.toml` runnable end-to-end via `wireproof run examples/thermal_beam/workflow.toml --mock-lean`

---

## 9. Acceptance Criteria (Definition of Done)

The implementation is complete when ALL of the following pass cleanly on `cachyos`:
1. `cargo test --workspace` — **100% pass, 0 warnings, 0 network calls**, covering:
   - Dimensional algebra & unit mismatch rejection
   - Domain interval subset/overlap/disjoint edge cases (incl. open/closed boundaries and NaN rejection)
   - Compatibility ranker pruning & proof-reuse closure math
   - All `MutationOp` variants + `MutationDiff` accuracy
   - Fault-injection benchmark achieving **`100%` fault detection** and **`0%` false positives** on equivalent rewrite
   - Lean 4 statement-lock rejecting altered theorem statements, altered hypotheses, `sorry`, `admit`, `axiom`, `unsafe`, and `native_decide`
   - Proof-repair loop succeeding on scripted diagnostic-then-fix AND aborting cleanly on tampered repair responses
   - OpenAI-compatible HTTP client against a local loopback mock server (including retry on 429/500 and secret redaction)
   - Sandboxed `NumericRunner` verifying timeout kill, stripped env (zero secret leak), pass/fail grading, and NaN rejection
   - Checkpointed `pipeline` crash-and-resume test
   - Full CLI end-to-end test on `examples/thermal_beam/` (validate, mutate, emit-lean, verify, test-numeric, draw SVG, bench-faults, rank-connections, run)
   - Offline CLI end-to-end tests of `extract`, `register` and `repair` against a loopback LLM server:
     - `extract` with plain text and with `--ingest-cmd`, valid and rejected candidates, and `--registry` feeding `rank-connections`;
     - `register` auto-detecting maps and compositions, with `--verify` catching a tampered blob;
     - `repair` succeeding on a reply that honours the lock, and aborting on tampered replies without Lean ever seeing them.
2. `cargo clippy --workspace --all-targets -- -D warnings` — **0 warnings**.
3. `cargo fmt --all -- --check` — **clean**.
4. Clean git history (small logical commits, zero AI co-author trailers, clean `git status`).
