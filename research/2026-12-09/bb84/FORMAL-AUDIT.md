# Formal supporting lemmas and exact finite audit

`CertificateLemmas.lean` compiled under Lean 4.33.1 with the Mathlib dependency
of formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The pinned Mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`.
With Lean's `elan` manager available, a fresh checkout can be prepared with:

```sh
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean /absolute/path/to/CertificateLemmas.lean
```

The local checker adds OMAStatements/OMAReductions library entries to its
checkout; this standalone file imports only Mathlib and does not require those
additions. The toolchain and dependency manifest themselves were unchanged.
The axiom report is in `CertificateLemmas-axioms.txt`: every reported theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, new
axioms, or `native_decide` occur in the submitted source.

The file verifies:

- the scalar Newton--Schulz update stays in [0,1] and increases;
- every finite inverse-root polynomial iterate yields a nonnegative lower
  approximation to the scalar square root, without a convergence assumption;
- the lower polynomial lifts through continuous functional calculus to PSD
  real-matrix order, including a version whose sole normalization condition
  is trace(H) <= 1;
- nonnegativity of the trace of a product of PSD matrices and the real-matrix
  quadratic trace monotonicity used by the certificate;
- compression error from T*T=A*A+C*C*, using Mathlib's operator-monotone square
  root on complex matrices;
- the squared Frobenius block-root error bound with factor 3;
- the abstract real-inner-product perturbation inequality for a linear isometry.

The complex matrix statements include real matrices by mathematical embedding,
but that embedding and the complete assembled certificate are not formalized
here. The identification of the implemented coupled iteration with the
functional-calculus polynomial is also outside the formalized scope.
The file does not prove the Schur representation, connect floating or
Arb code to Lean, or validate the complete physical security reduction.

`exact_schur.py` is an independent rational audit of the Schur representation.
It constructs the full tensor-channel state using a Walsh kernel and constructs
the sector matrices separately with direct binomial Krawtchouk sums. Diagonal
similarity removes the irrational square-root row factors. Multiplicity is
outside each physical block, unlike the aggregate blocks in the production
certificate, and is explicitly accounted for in every comparison.

Run `python exact_schur.py` with python-flint 0.9.0. The completed audit checks
n=1,...,6, error rates 1/7, 107/800 and 5351/40000, and two deterministic positive
integer weight laws. All 108 characteristic-polynomial identities for R+tS,
t=0,1,2, and all 1080 mixed-trace identities for words of lengths 1 through 4
passed exactly over the rationals. Normalizations and sector dimensions were
also checked. These finite checks strengthen regression evidence; they do not
prove the representation for arbitrary n.

The production certificate, its analytical derivation, and its limitations
remain in [DERIVATION.md](DERIVATION.md). General matrix facts are standard;
these are supporting verification artifacts, not claims of new theorems.
