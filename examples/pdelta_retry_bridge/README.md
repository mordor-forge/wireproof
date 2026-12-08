# Cross-Domain Worked Example: Structural P-Delta Buckling ↔ Distributed Systems Retry Storms

This example demonstrates how `wireproof` correlates two seemingly unrelated domains—**structural mechanics** (Euler column buckling / P-Delta amplification) and **distributed software systems** (M/M/1 microservice RPC queueing with geometric retries)—via exact SI dimensional typing and interval domain admissibility.

## The Structural Isomorphism

1. **Parent A (`parents/structural_p_delta.json` — Structural Engineering):**
   - Axial load $F \in [0, 80\,\text{kN}]$ and Euler critical buckling load $F_{\text{cr}} \in [100\,\text{kN}, 1\,\text{MN}]$ → dimensionless load ratio $\rho = F / F_{\text{cr}} \in [0, 0.8]$.
   - Second-order P-Delta deflection amplification law: $\text{DAF} = 1 / (1 - \rho) \in [1, 5]$.
2. **Parent B (`parents/rpc_service.json` — Distributed Systems):**
   - Offered RPC arrival rate $\lambda \in [0, 600]\,\text{s}^{-1}$ and service capacity $\mu \in [1000, 10000]\,\text{s}^{-1}$ → dimensionless utilization $\rho = \lambda / \mu \in [0, 0.6]$ and zero-load service time $W_0 = 1/\mu \in [0.1, 1]\,\text{ms}$.
3. **Coupled Bridge (`mutation.json` → `child.json`):**
   - Replaces the structural buckling source with RPC utilization plus geometric retry load amplification $\rho_{\text{eff}} = \rho / (1 - p_{\text{retry}})$ ($p_{\text{retry}} \in [0, 0.25]$), **directly reusing the structural P-Delta law** to bound congested microservice latency $W = W_0 \cdot \text{DAF}$ against metastable retry-storm collapse.

## Run End-to-End

```bash
# Offline (mock Lean verifier):
cargo run -q -p wireproof-cli -- run examples/pdelta_retry_bridge/workflow.toml --mock-lean

# With real Lean 4:
cargo run -q -p wireproof-cli -- run examples/pdelta_retry_bridge/workflow.toml --lean /path/to/lean
```

## Recorded Outputs

- **Connection ranker (`wireproof rank-connections <run_dir>/registry`):** 81.2% pruned (22 by SI dimension + 4 by domain), discovering the cross-domain `GuaranteedSubset` bridges (`rpc_utilization.rho -> p_delta_amplification.rho`, `retry_load_amplification.rho_eff -> p_delta_amplification.rho`, `p_delta_amplification.daf -> amplified_latency.daf`) with **2.00×** proof-reuse multiplier.
- **Lean 4.36.0 (`retry_bridge.lean`):** 3/3 statement-locked theorems verified (`pdelta_margin_pos`, `retry_eff_subcritical`, `pdelta_ceiling_5x`) using standard axioms only.
- **Discrete-event M/M/1 retry simulator (`check_retry_queue.py`, 300,000 samples):** simulated latency `2.674 ms` vs structural P-Delta prediction `2.667 ms` (`0.28%` relative error).
- **Fault benchmark (`wireproof bench-faults`):** 8/8 faults detected (100%), 0% false positives.
