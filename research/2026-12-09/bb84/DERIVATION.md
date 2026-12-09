# Finite exchangeable BB84 affinity witness

This note specifies an independently implemented finite matrix calculation. It does **not** solve the optimal one-way BB84 threshold. Each tested error rate in this package is below the previously submitted achievable boundary 1 - sqrt(3)/2. The physical reduction and the outer repetition criterion are those of [Denis Titov / DTitovAI, Physics Commons 231](https://github.com/OpenRSI-Foundation/physics-commons/issues/231), [pinned proof](https://github.com/DTitovAI/physics-commons-research/blob/1b6ca2bf8e7dacfbef4d582bc74be350a97ad83b/pc-250-correlated-noise/proof.md). That submission remains a mathematical-review source, not a theorem validated by this code.

## Stochastic encoder and affinities

Let the inner length be n = 256 and let P_k = w_k / W, where the 257 positive integer weights w_k are in `arb-weights.json` and W is their sum. For a fair logical bit U = +, draw a weight k with law P and a uniformly random binary word C of that weight. For U = -, use the reflected law Q_k = P_(n-k). Alice publishes X xor C, where X is her uniform raw block. This mask is independent of U and C. Bob can remove it to observe C through a binary symmetric channel with crossover p. Eve, after the corresponding reversible phase correction, sees the tensor product channel

    |psi_0> = sqrt(1-p)|0> + sqrt(p)|1>,
    |psi_1> = sqrt(1-p)|0> - sqrt(p)|1>.

For arbitrary exchangeable P the two states are related by the involution Z tensor n. The diagonal-instrument argument in the pinned source extends to this encoder: independent Pauli errors give an Eve marginal from which the marginals with other bit/phase correlations can be simulated. The applicability of the usual asymptotic BB84 security reduction is a cited ingredient, not an output of a numerical test.

Write C_B for the classical affinity of Bob's two distributions and C_E = Tr(sqrt(E_+) sqrt(E_-)) for Eve's Petz affinity. These are **not** the trace norm fidelity. Strict C_E > C_B is the source's sufficient condition for a positive asymptotic entropy difference after a sufficiently long even outer repetition. All weights are positive and p is strictly between zero and one half, so both finite density matrices have full rank.

## Exact Bob calculation

Write p=u/v with integers 0<u<v/2. Set a(z)=u+(v-u)z and b(z)=(v-u)+uz. Let

    y(z) = sum_k w_k a(z)^k b(z)^(n-k),
    D = W v^n.

Then y_j/D is the probability of output weight j. The conditional distribution within each weight is uniform; these combinatorial factors cancel in the affinity. Reflection gives

    C_B = sum_(j=0)^n sqrt(y_j y_(n-j)) / D.

The polynomial coefficients are computed as exact integers using FLINT. The code asserts sum_j y_j = D. Only the final square roots and additions use Arb enclosures.

## Schur block representation

For sector k = 0,...,floor(n/2), put m=n-2k and g_k=binom(n,k)-binom(n,k-1), with binom(n,-1)=0. Define the integer Krawtchouk polynomial

    K_l(r) = sum_j (-1)^j binom(r,j) binom(m-r,l-j).

Its three-term recurrence is evaluated with exact Python integers, with every division checked. Set

    F_k[r,l] = K_l(r) sqrt(
        g_k 4^k binom(m,r) (v-u)^(m-r+k) u^(r+k)
        / (v^n binom(m,l) binom(n,k+l))).

The multiplicity-weighted block is

    R_k = F_k diag(P_k,...,P_(n-k)) F_k^T.

This follows from the Schur-Weyl decomposition of A tensor n for
A=[[sqrt(1-p),sqrt(1-p)],[sqrt(p),-sqrt(p)]]. On sector k this action is (det A)^k Sym^m A, with multiplicity g_k. The input diagonal weight operator acts on the l-th symmetric basis vector by P_(k+l)/binom(n,k+l). Squaring the determinant factor yields [4p(1-p)]^k, and the symmetric-power matrix elements yield K_l(r) sqrt(binom(m,r)/binom(m,l)) (1-p)^((m-r)/2) p^(r/2). Combining them gives the displayed F_k.

Complementing l changes K_l(r) by (-1)^r and leaves the relevant binomial factors invariant. Therefore the reflected block is J R_k J, where J[r,r]=(-1)^r. Multiplicity has already been absorbed into R_k; homogeneity of the affinity gives

    C_E = sum_k Tr(sqrt(R_k) J sqrt(R_k) J).

The trace of all R_k is one. This formula was compared with the full 2^n-dimensional tensor construction for n=1,2,3,4,6,7. Such tests detect implementation errors but do not replace the algebraic decomposition above.

## Certified row truncation

Let R be any positive semidefinite block, beta=Tr R, and Pi the projection onto its first d rows, where d=min(row_cap,m+1). Let B=Pi R Pi (embedded by zero on the complement) and tau=Tr((I-Pi)R). Since Pi commutes with J, the same beta and tau apply to JRJ.

Write sqrt(R) in block form [[A,C],[C*,D]], and set T=sqrt(Pi R Pi) on the retained subspace. Then T^2=A^2+CC*. Operator monotonicity of the square root gives T>=A. As Tr(A(T-A))>=0,

    ||T-A||_F^2 <= Tr(T^2-A^2) = ||C||_F^2.

Consequently

    ||sqrt(R)-sqrt(B)||_F^2
      <= 3||C||_F^2 + ||D||_F^2 <= 3 tau.

Hilbert-Schmidt Cauchy-Schwarz, with ||sqrt(R)||_F=sqrt(beta) and ||sqrt(B)||_F<=sqrt(beta), now gives

    |aff(R,JRJ) - aff(B,JBJ)| <= 2 sqrt(3 beta tau).

The code computes beta and tau from all original diagonal entries as sums of nonnegative exact-rational quantities enclosed by Arb. No discarded matrix entry is presumed zero.

## Polynomial lower square root

Choose an exact power of two s > beta and put H=B/s. Its spectrum lies in [0,1]. Start Y_0=H, Z_0=I and repeat the specified finite number of times

    T_j = (3I - Z_j Y_j)/2,
    Y_(j+1) = Y_j T_j,
    Z_(j+1) = T_j Z_j.

In exact arithmetic these matrices are commuting polynomials in H, and Y_j=H Z_j. For an eigenvalue lambda>0, t_j=sqrt(lambda) z_j starts in [0,1] and obeys t_(j+1)=t_j(3-t_j^2)/2, which stays in [0,1]. At lambda=0 the eigenvalue of Y_j is zero. Hence 0<=Y_j<=sqrt(H) for **every finite j**. No assertion about convergence, eigenvalue conditioning, or the smallest eigenvalue is needed.

Conjugation by J preserves positive semidefinite order. If 0<=Y<=S then
Tr(S J S J)-Tr(Y J Y J) = Tr((S-Y) J S J)+Tr(Y J(S-Y)J)>=0.
Therefore

    s Tr(Y_j J Y_j J) - 2 sqrt(3 beta tau)
      <= aff(R,JRJ).

Arb encloses the finite polynomial computation with 2048-bit precision, including every matrix product and cancellation. The scale chosen initially with a floating logarithm is subsequently checked by the strict Arb comparison beta<s and doubled if necessary; correctness does not depend on the floating estimate.

All block affinities are nonnegative. It is therefore safe to omit sectors beyond the last recorded sector, or any computed block lower bound that is not strictly positive. The resulting sum is a rigorous **lower bound**, not an enclosure of C_E itself. Subtracting the enclosed C_B proves strict advantage only if the resulting interval is entirely positive.

## Finite outer repetition and scope

For an even outer length N, the pinned source supplies the following sufficient log-domain inequality, where c_E is any certified positive lower bound for C_E and c_B any certified upper bound for C_B in (0,1):

    N log(c_E/c_B) > log(32e/9)
      + log(1+4 sqrt(N(c_E^(-1)-1)))
      + log(1+log(2)-N log(c_B)).

The left side uses the adverse lower/upper choices. Both entropy bounds are monotone in the required directions. `outer_bound.py` evaluates this condition in Arb using conservative decimal rational constants independently checked against the certificate.

The resulting construction concerns asymptotic coding, not a useful finite-key rate. An inner block of 256 can be smaller than a previous explicit construction at the same error rate while requiring a much larger outer repetition. We make **no claim of reduced total raw-bit cost**, optimality, a new threshold, or independent certification of the complete security theorem.

## Provenance

The channel model and affinity-to-key criterion are credited above to DTitovAI and its cited primary literature. The arbitrary exchangeable search, exact Schur calculation, polynomial certificate, projection error proof, and implementation were developed in this session. A previous double-precision eigendecomposition produced a false positive at p=0.13398; `svd-audit.json` records its rejection by an independent factor-SVD calculation. That result is excluded from all claims here.
