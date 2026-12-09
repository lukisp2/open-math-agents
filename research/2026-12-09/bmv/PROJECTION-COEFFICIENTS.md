# A coefficientwise projection case of the refined BMV lower bound

Status: mathematical derivation with finite exact combinatorial audits, not a
Lean proof and not a solution of the general problem. Written 2026-12-09.

## Statement

Let P,Q be orthogonal projections on a finite-dimensional complex Hilbert
space. For positive integers n,m and nonnegative a,b, the normalized trace
word average of n copies of exp(aP) and m copies of exp(bQ) is at least
Tr exp(naP+mbQ). In fact every Taylor coefficient of the difference at (0,0)
is nonnegative. Scalar multiples of the identity may be added to either
generator without changing the exponential inequality.

This covers Hermitian matrices with at most two eigenvalues, in any
dimension. The resulting exponential inequality is a consequence of the
known dimension-two case and the simultaneous block decomposition of two
orthogonal projections; no novelty is claimed for that inequality.

## 1. Uniform projection words decrease under insertion

Write F(r,s) for the mean trace of all words with r copies of P and s copies
of Q, including F(0,0)=d, F(r,0)=rank(P) for r>0 and F(0,s)=rank(Q) for s>0.

For r,s>0, cyclicity of trace and idempotence reduce each word to
Tr((PQ)^k), where k is its number of cyclic P-runs. This equals
Tr((PQP)^k). Since 0 <= PQP <= I, this trace is nonnegative and decreases
as k increases.

Start with a uniform *linear* binary word of length r+s. Insert P at a
uniform choice of its r+s+1 gaps, keeping the endpoints as distinct gaps.
Each resulting word has exactly r+1 preimages when a preimage includes
which P is deleted. Thus the result is uniform among words with counts
(r+1,s). Insertion never decreases the number of cyclic runs, so the trace
cannot increase. The cases where one count is initially zero follow from
Tr(PQ) <= min(rank(P),rank(Q)); insertion into the empty word follows from
rank(P),rank(Q) <= d. Consequently

    F(r+1,s) <= F(r,s),       F(r,s+1) <= F(r,s).

For rank-one projections, c=Tr(PQ) belongs to [0,1] and explicitly

    F(r,s) = sum_{k=1}^{min(r,s)}
      (r+s)/k * C(r-1,k-1)*C(s-1,k-1)/C(r+s,r) * c^k

when both counts are positive. Counting a distinguished start of a cyclic
P-run proves this formula: there are C(r-1,k-1) and C(s-1,k-1)
compositions, r+s choices of the distinguished position, and each word
is counted k times.

## 2. Taylor coefficients as slot occupancy

Fix a Taylor bidegree (r,s). Label r P-tokens and independently assign
each uniformly to one of n distinguishable P-slots. Likewise assign s
Q-tokens to m distinguishable Q-slots. Order all n+m distinguishable
slots uniformly, then forget their labels. Their P/Q word is uniform.

Expanding every exponential shows that the coefficient of a^r b^s in
the mean trace is

    n^r m^s/(r! s!) * E[ trace of the resulting token word ].

Indeed an occupancy vector (r_1,...,r_n) has r!/product r_i! labeled
assignments. Division by r! gives exactly the exponential coefficient
product 1/r_i!, and similarly for Q.

By idempotence, a nonempty slot contributes just one P or Q. If R,S are
the numbers of occupied slots, then 0<=R<=r and 0<=S<=s. Conditional on
the occupied subsets, their relative order in a uniform permutation is
uniform, so the conditional mean trace is F(R,S). In contrast the
coefficient of a^r b^s in Tr exp(naP+mbQ) is

    n^r m^s/(r! s!) * F(r,s).

The insertion inequality proves E[F(R,S)] >= F(r,s). All series converge
absolutely in finite dimension, so summing the coefficient inequalities
for a,b>=0 proves the statement. A zero token count is harmless: a
positive token count occupies at least one slot, and all pure words have
the same trace.

For independent auditing, the occupied-slot law is

    Pr(R=k) = (n)_k * S(r,k) / n^r,

where S(r,k) is a Stirling number of the second kind. The attached script
checks this against exhaustive labeled assignment, and checks the full
coefficient coupling independently by enumerating the original slot
words and assignments.

## Scope and prior work

Daniel Haegele, arXiv:2611.00129v1, Theorem 1(b), already proves the
exponential lower bound for all two-dimensional Hermitian inputs and all
n,m. Proposition 1 uses nonnegative closed-path weights in an eigenbasis
of one factor, yielding an even stronger product comparison. Our
coefficient argument is recorded as a restricted mechanism, without a
novelty claim. The two-projection case also reduces to blocks of dimension
at most two by the canonical decomposition of a pair of projections.

Source inspected: https://arxiv.org/html/2611.00129v1

The mechanism does not cover arbitrary positive generators. Its crucial
idempotent coalescence fails for those generators. Moreover universal
coefficientwise positivity is false: at n=m=1 and bidegree (5,5) it would
assert the upper refined BMV inequality contradicted by Cha and Lee,
arXiv:2603.19927. Thus this argument cannot be promoted to a universal
coefficient comparison merely by removing the projection hypothesis.

## Executed finite audits

Run `python3 projection_check.py` (standard library only). On 2026-12-09:
216 exact rational run-formula/monotonicity cases, 77,112 individual
insertions, 20 occupancy distributions and 81 full coefficient-coupling
cases passed. These finite checks are not a formal proof of the theorem.
