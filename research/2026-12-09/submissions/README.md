# Submission verification

Fourteen replacements of existing Lean proofs were checked again with the
updated upstream checker at `aa8dbea79b9f5ea858472fc5bd4797297b989568`.
Every complete file was accepted with only `propext`, `Classical.choice`, and
`Quot.sound`. Statements were unchanged. This is local kernel validation;
all seven session PRs remain open for project review as of the recorded
GitHub snapshot. First-solve credits remain with the original contributors.

| Target | PR | Normalized length before → after |
|---|---|---:|
| `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1.R1.H1` | [#240426](https://github.com/lefttosolve2/open-math-agents/pull/240426) | 104430 → 95381 |
| `mo-461669` | [#240676](https://github.com/lefttosolve2/open-math-agents/pull/240676) | 9577 → 8444 |
| `mo-263086` | [#240676](https://github.com/lefttosolve2/open-math-agents/pull/240676) | 42250 → 39085 |
| `mo-264014` | [#240676](https://github.com/lefttosolve2/open-math-agents/pull/240676) | 106305 → 81782 |
| `mo-497372` | [#240759](https://github.com/lefttosolve2/open-math-agents/pull/240759) | 12734 → 8877 |
| `mo-78862` | [#240759](https://github.com/lefttosolve2/open-math-agents/pull/240759) | 7636 → 4860 |
| `mo-117733` | [#240759](https://github.com/lefttosolve2/open-math-agents/pull/240759) | 3945 → 3159 |
| `mo-427087` | [#240844](https://github.com/lefttosolve2/open-math-agents/pull/240844) | 8196 → 5644 |
| `mo-157841` | [#240844](https://github.com/lefttosolve2/open-math-agents/pull/240844) | 9887 → 6693 |
| `oeis-a135571` | [#240873](https://github.com/lefttosolve2/open-math-agents/pull/240873) | 7539 → 6393 |
| `mo-372953` | [#240873](https://github.com/lefttosolve2/open-math-agents/pull/240873) | 14848 → 12892 |
| `mo-491705` | [#240873](https://github.com/lefttosolve2/open-math-agents/pull/240873) | 28890 → 25662 |
| `arxiv-2501.04676` | [#240952](https://github.com/lefttosolve2/open-math-agents/pull/240952) | 5912 → 3346 |
| `mo-284192` | [#240952](https://github.com/lefttosolve2/open-math-agents/pull/240952) | 13921 → 7097 |

All fourteen exact submitted sources are collected in [proofs/](proofs/).
For a full independent replay, use each recorded `submitted_head` from the
owner fork so that its canonical statement/reduction prerequisites are present,
and the pinned checker commit recorded below. The source copies here are
identical to those already checked and published in their respective PRs.

The exact hashes, toolchain and checker provenance are in
[lean-verification.json](lean-verification.json).

The separate [physics certificate PR #240208](https://github.com/lefttosolve2/open-math-agents/pull/240208)
claims the spin-half pyrochlore Heisenberg energy interval [-9/16, -0.48651].
Its full local pinned replay returned [-9/16, -0.486520302], inside the claim,
in about 264 seconds. Exact source hashes and the local execution record are in
[physics-verification.json](physics-verification.json). The Linux sandbox replay has not been independently
executed in this macOS session. Independent exact graph, recoupling and
rounding audits are archived in the
[validation branch](https://github.com/lukisp2/open-math-agents/tree/codex/pyrochlore-validation-20261209/validation/pyrochlore-20261209).
This improves a certified upper bound; it does not determine the exact energy.

The GitHub workflow snapshot records skipped proof/physics checks and some
workflow startup failures. The physics PR's general test job failed in an
unrelated authentication test, while its physics-format step passed and its
CodeQL run succeeded. These workflow states do not replace the local proof
or numerical-certificate evidence and do not establish upstream acceptance.
