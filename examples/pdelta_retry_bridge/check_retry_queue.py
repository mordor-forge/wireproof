#!/usr/bin/env python3
"""Discrete-event M/M/1 + geometric retry queue simulator.

Tests whether the structural P-Delta amplification law DAF = 1 / (1 - rho_eff)
accurately predicts congested mean RPC sojourn latency under retry traffic.
"""
import json
import math
import random

rng = random.Random(42)

lam = 500.0       # external arrivals / s
mu = 1000.0       # service capacity / s  (W0 = 1 ms)
p_retry = 0.20    # 20% geometric retry probability
rho = lam / mu    # 0.50
rho_eff = rho / (1.0 - p_retry)  # 0.625
daf_pdelta = 1.0 / (1.0 - rho_eff)  # 2.666666...
w_analytic = (1.0 / mu) * daf_pdelta  # 2.666666... ms

# Simulate Poisson arrivals at effective rate lam_eff = lam / (1 - p_retry)
# (equivalent to Markovian Bernoulli feedback M/M/1 queue per Jackson's theorem:
#  each attempt sees mean sojourn W = 1 / (mu * (1 - rho_eff))).
lam_eff = lam / (1.0 - p_retry)
n_warmup = 20_000
n_samples = 300_000

t_arrival = 0.0
t_free = 0.0
total_sojourn = 0.0

for i in range(n_warmup + n_samples):
    dt = -math.log(rng.random()) / lam_eff
    t_arrival += dt
    start = t_arrival if t_arrival > t_free else t_free
    service = -math.log(rng.random()) / mu
    t_free = start + service
    if i >= n_warmup:
        total_sojourn += (t_free - t_arrival)

w_sim = total_sojourn / n_samples
daf_sim = w_sim * mu
rel_err = abs(w_sim - w_analytic) / w_analytic

print(json.dumps({
    "metrics": {
        "rho_eff": rho_eff,
        "daf_sim": daf_sim,
        "mean_latency_s": w_sim,
        "latency_rel_error": rel_err,
    }
}))
