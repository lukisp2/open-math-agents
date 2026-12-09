# Certified finite exchangeable BB84 affinity witnesses

These are reproducible finite matrix certificates with inner length **256**.
They do not improve the submitted one-way BB84 boundary 1-sqrt(3)/2
(about 13.39746%) and do not establish an optimal threshold. The complete
security reduction and sufficient outer criterion are attributed to
[DTitovAI / Physics Commons 231](https://github.com/OpenRSI-Foundation/physics-commons/issues/231),
[pinned proof](https://github.com/DTitovAI/physics-commons-research/blob/1b6ca2bf8e7dacfbef4d582bc74be350a97ad83b/pc-250-correlated-noise/proof.md).

| Case | Error probability | Certified advantage lower expression (approx.) | Sufficient outer N | Total raw bits |
|---|---|---:|---:|---:|
| [p1335](p1335/) | 267/2000 | 9.258062927e-08 | 268435456 | 68719476736 |
| [p1336](p1336/) | 167/1250 | 2.009688049e-08 | 2147483648 | 549755813888 |
| [p1337](p1337/) | 1337/10000 | 2.36758127e-09 | 17179869184 | 4398046511104 |
| [p13375](p13375/) | 107/800 | 5.449866818e-10 | 68719476736 | 17592186044416 |
| [p133775](p133775/) | 5351/40000 | 8.173898975e-11 | 549755813888 | 140737488355328 |
| [p13378](p13378/) | 6689/50000 | 5.738335626e-11 | 1099511627776 | 281474976710656 |

Each positive result uses exact frozen integer weights and 2048-bit Arb ball
arithmetic. The code evaluates a finite polynomial lower matrix square root,
subtracts a proved projection-tail penalty, and uses an exact integer
polynomial for Bob. No eigensolver is used in the certificates. All omitted
sectors contribute nonnegative affinities. See [DERIVATION.md](DERIVATION.md).

Run each case from its own directory as documented there. Python 3.11.9 and
python-flint 0.9.0 were used. Runtime depends on hardware and concurrent jobs;
per-run times and all sector bounds are in the result JSON files. The p1335
certificate was replayed from its packaged sources, giving the same strict
bound. Independent small-n audits were executed at every included error
probability, with NumPy 2.3.3 and SciPy 1.17.1.

`CE_lower_enclosure` is an enclosure of a calculated **lower-bound expression**,
not an enclosure of the true Eve affinity. The outer lengths are the first
successful powers of two in the documented tested range, not minimal lengths.
Their sufficiency is conditional on the cited finite outer entropy inequality;
the complete physical security theorem is not independently formalized here.

The p1335 construction uses 68,719,476,736 raw bits per logical block under this
sufficient bound. The pinned earlier construction uses 6400*1048576 =
6,710,886,400 at that error rate. A smaller inner block therefore does **not**
give a smaller total cost: our sufficient p1335 total is 10.24 times larger.
These are existence witnesses with tiny asymptotic rates, not practical
finite-key protocols.

These are research artifacts, not drop-in submissions to the current physics
runner: they require python-flint, outside its fixed NumPy/mpmath environment,
and the recorded full interval runs on this host exceed its 600-second limit.
A contract submission would additionally need the full security reduction
reviewed and the verifier adapted and replayed under the official limits.

`svd-audit.json` records a rejected floating-eigendecomposition false positive
at p=0.13398; factor SVD reverses its claimed advantage. `finite-p-scan.json`
is a fixed-law exploratory scan, not an optimality statement. The numerical
optimizers reached iteration limits; global optimality is never asserted.

Code: Apache-2.0, consistent with the parent repository. Mathematical model
and outer criterion: Denis Titov / DTitovAI and references in the pinned proof.
Search, independent finite certificate and audit implementation: lukisp2 with
Codex (GPT-6, exact runtime identifier not exposed), 2026-12-09.

[Formal supporting lemmas and exact rational audit](FORMAL-AUDIT.md) document the separately executed Lean and rational checks.

The final [13.38% exploratory retry](exploratory-1338-retry.json), seeded from the improved 13.378% law, stopped after 800 iterations with log(CE/CB) = -1.2741474542922334e-10. It remains a failed local search, is not interval-certified, and is excluded from the six certified cases above.
