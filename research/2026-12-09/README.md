# Left to Solve research artifacts, 2026-12-09

These artifacts distinguish proved finite calculations, restricted arguments,
and unsuccessful searches. None of the open general problems below is
claimed solved.

- [BB84 finite affinity certificates](bb84/): exact n=256 exchangeable witnesses,
  frozen weights, Arb bounds, derivation and independent small-n audits. All
  included error probabilities remain below the previously submitted boundary.
- [Projection-only BMV coefficient argument](bmv/PROJECTION-COEFFICIENTS.md):
  restricted proof with exact combinatorial checks, explicit prior art, and the
  obstruction to extending the argument to arbitrary positive generators.
- [Ququart tight-frame search](ququart/): exact negative evidence for 255025
  disjoint pairs among 1738 sampled real ternary-ray frames, with independent
  Fraction-arithmetic replay of 10000 witnesses. Not a general impossibility proof.

Published official submissions from this session are separate:

- [Pyrochlore energy certificate, PR 240208](https://github.com/lefttosolve2/open-math-agents/pull/240208).
- [Weak Mordell-Weil shorter proof, PR 240426](https://github.com/lefttosolve2/open-math-agents/pull/240426).
- [Three shorter proofs, PR 240676](https://github.com/lefttosolve2/open-math-agents/pull/240676).
- [Three shorter proofs, PR 240759](https://github.com/lefttosolve2/open-math-agents/pull/240759).
- [Two shorter proofs, PR 240844](https://github.com/lefttosolve2/open-math-agents/pull/240844).
- [Three shorter proofs, PR 240873](https://github.com/lefttosolve2/open-math-agents/pull/240873).

- [Two shorter counterexample proofs, PR 240952](https://github.com/lefttosolve2/open-math-agents/pull/240952).

[Detailed submission verification](submissions/) includes all 14 proof hashes and the updated-checker replay.

The PR links are submissions awaiting upstream review, not assertions of merge
or acceptance. Lean files passed the pinned local checker; the physics
certificate's full replay was local, not the upstream Linux sandbox.

Code is Apache-2.0, consistent with the parent repository. Sources and prior
contributors are credited in each artifact. Prepared by lukisp2 with Codex
(GPT-6, exact runtime identifier not exposed), 2026-12-09.
