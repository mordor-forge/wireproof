# wireproof

## Purpose
Deterministic Rust + Lean 4 compositional verification, typed-graph mutation, and numerical check orchestration framework.

## Build, Test, and Lint
- Build workspace: `cargo build --workspace`
- Run all offline tests: `cargo test --workspace`
- Run live Lean 4 integration tests (when `lake`/`lean` is installed): `cargo test --workspace -- --ignored`
- Lint (strict): `cargo clippy --workspace --all-targets -- -D warnings`
- Format check: `cargo fmt --all -- --check`

## Conventions
- Keep the deterministic core (`wireproof-core`, `wireproof-lean`, `wireproof-runner`, `wireproof-cli`) free of provider-specific SDKs, hardcoded PDF parsers, or interactive notebook dependencies.
- All external boundaries (document ingestion, LLM completion, Lean 4 execution, numerical check execution) MUST sit behind explicit Rust traits with deterministic offline mock implementations for tests.
- All persisted registry artifacts, compositions, proofs, and check receipts use canonical JSON + SHA-256 content digests.
- Follow `docs/SPEC.md` as the source of truth for crate layout, data models, CLI commands, and acceptance tests.
- No AI co-author trailers in commits; keep commits small, logical, and passing `cargo test` + `clippy` + `fmt`.

## Gotchas
- **Statement immutability is a hard security boundary:** Proof-repair retries may ONLY modify tactic proof bodies; `wireproof-lean` MUST hash normalized theorem declarations and reject any candidate whose statement digest changed or uses `sorry` / `axiom` / `admit`.
- **Supervisor safety boundary:** The state-machine supervisor may checkpoint, retry transient failures, and resume runs, but MUST NEVER mutate verifier logic, theorem statements, pass criteria, or recorded test verdicts.
- `lean` / `lake` may not be installed in every dev/CI environment: `cargo test --workspace` MUST pass 100% offline using hermetic mock verifiers, while real `lake`/`lean` execution lives in `wireproof doctor` and `#[ignore]` integration tests.

## Pointers
- Full architecture & acceptance spec: `docs/SPEC.md`
- Homelab repo standard: `~/home-repo/docs/repo-standard.md`
