# Negative search among sampled real ternary-ray frames

6000 seeded LP objectives yielded 1738 distinct positive tight frames on the
40 projective rays with entries in {-1,0,1}^4. All covariance identities were
reconstructed rationally. Every one of the 255025 disjoint pairs among these
sampled frames admitted a fully transversal basis pairing. This does not
exhaust all frames on these rays or all dimension-four quantum measurements.

Reproduce after installing requirements.txt:

```sh
OPENBLAS_NUM_THREADS=1 python search.py
python replay.py
OPENBLAS_NUM_THREADS=1 python search.py --all
```

The first run generates 10000 pairing witnesses in search-result.json.
Independent Fraction Gaussian elimination replay checked all their 160000
transversals and all 1738 covariance identities. The all-pairs run stores a
SHA256 of its full pairing stream and summary; it does not retain every
pairing. The large generated witness files are intentionally reproducible
outputs rather than checked-in files. A numerical optimizer proposes weights,
but no candidate is accepted before an exact rational identity check.

The transversal criterion and rank-three theorem are from
[Cruzeiro, arXiv:2608.05092v2](https://arxiv.org/html/2608.05092v2), Section IV.1.
A common ray allows projection onto its orthogonal complement and use of
that rank-three theorem, which explains the skipped pairs. This search
produced no separating game, no general impossibility proof and no Lean
solution. Code: Apache-2.0; lukisp2 with Codex, 2026-12-09.
