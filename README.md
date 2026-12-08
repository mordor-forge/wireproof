# wireproof

Deterministic Rust + Lean 4 framework for building, composing, mutating, formally verifying, and numerically checking typed mathematical and physical system models.

## Why `wireproof`

Most model-composition toolkits wrap fragile scripts around a single LLM SDK, hardcoded document parsers, and unchecked generated code. `wireproof` separates deterministic engineering guarantees from pluggable model providers:

- **Typed compositional graph engine (`wireproof-core`):** Represents laws/components as typed maps with explicit input/output ports, physical dimensions, and admissible domain predicates. Ranks candidate connections by interface & domain compatibility before invoking solvers.
- **Statement-locked Lean 4 verification (`wireproof-lean`):** Emits structured Lean 4 modules with cryptographic statement fingerprints so automated proof-repair retries can refine tactic proofs without ever weakening or altering theorem statements.
- **Structural mutation & diff engine (`wireproof-core`):** Applies deterministic graph edits (`AddMap`, `ReplaceMap`, `SpliceChain`, `CoupledFeedback`) and computes exact parent-invariant preservation diffs.
- **Sandboxed numerical test runner (`wireproof-runner`):** Runs declared pass/fail numerical checks in isolated subprocesses with hard wall-clock/memory limits and immutable signed check receipts.
- **Provider-agnostic LLM adapter (`wireproof-llm`):** Clean OpenAI-compatible HTTP client (works with local inference endpoints, proxies, or offline deterministic mocks for CI).
- **Deterministic supervisor & SVG renderer (`wireproof-cli`):** Checkpointed state-machine orchestration (retries & crash recovery only; zero runtime self-modification of verifiers or workflow code) plus zero-dependency SVG string-diagram export.

## Build & Test

```bash
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all -- --check
```

## Documentation

- Engineering specification & acceptance criteria: [docs/SPEC.md](docs/SPEC.md)
- Agent working rules: [AGENTS.md](AGENTS.md)
