# A variational upper bound from optimized Krylov partner states

For the spin-1/2 nearest-neighbour pyrochlore Heisenberg antiferromagnet at
unit exchange, this certificate claims

\[
  -9/16\le e_0\le -0.4853855.
\]

This is an enclosure of the thermodynamic energy per site, not an exact
energy or a determination of the phase. The new contribution is the upper
endpoint. It improves the independently replayed `-0.485169919` endpoint of
[PR 229353](https://github.com/lefttosolve2/open-math-agents/pull/229353).

A newer, independently replayed capacity-two construction in
[PR 237283](https://github.com/lefttosolve2/open-math-agents/pull/237283)
reaches a stronger upper endpoint (approximately `-0.486373`). This branch
preserves an independently checked improvement of the capacity-one method;
it does not claim the strongest pending bound or a solution of the problem.

## Attribution and change

The 24-spin ring geometry and integer spin operators originate in
[futurum-dev's PR 219244](https://github.com/lefttosolve2/open-math-agents/pull/219244).
The superposition over matchings, orthogonal partner labels, exact packet
evaluation and vacancy recursion originate in
[stalkermustang's PR 222502](https://github.com/lefttosolve2/open-math-agents/pull/222502).
The edge-dependent rational shifts and stronger terminal vacancy bounds come
from [thomasharvey94's PR 229353](https://github.com/lefttosolve2/open-math-agents/pull/229353).
The corresponding verifier routines are adapted under Apache-2.0, with credit
retained in `run.py`.

Here the local trial space is enlarged by applying the ring Hamiltonian
once to each endpoint state and rounding to bounded integer amplitudes.
Both orthogonal partner frames in this larger space are then optimized
jointly with the 24 edge shifts. Previously, optimizing only the shifts
left the partner frames and their smaller span fixed.
The numerical search uses rotations in the positive subspaces of the local
Gram matrices and a matching cavity approximation as its objective. It then
rounds the frame coefficients to integer seeds and the shifts to multiples of
`1/1000000`. Neither the cavity approximation nor the optimizer is used to
certify the final result. Only the fixed seeds and shifts enter `run.py`.

## Finite trial states and their energy

The code checks a periodic partition of the pyrochlore sites into 24-spin
rings: four rings and 96 spins per translation cell. Integer coordinates,
the translation lattice index, pairwise inequivalence modulo that lattice,
internal bonds and every external nearest-neighbour contact are checked.
Every contact is a complete two-by-two set of physical bonds and each site
has degree six.

The ring vacuum is a nonzero integer vector with total magnetization zero
and even global spin-flip parity. It is selected by a floating-point Lanczos
calculation, but need not be an eigenvector. The certificate evaluates its
Rayleigh quotient exactly. Local vectors are obtained by applying endpoint
spin operators to this vacuum, together with bounded integer approximations
to the image of each such vector under `4 H_ring`. The integer image fits
exactly in float64 before its rescaling; rescaling and rounding merely
choose another trial vector. The certificate checks the required neutral
spin-flip parity exactly and evaluates all its matrix elements anew.
There are 34 raw vectors per magnetization sector and 16 partner states.
Exact integer Gram-Schmidt gives mutually
orthogonal partner labels in the neutral and raised sectors. The lowered
sector is the spin-flipped raised sector. The neutral partner states are
odd under spin flip and hence orthogonal to the vacuum. All required Gram
orthogonality identities are checked exactly.

For an edge `e={u,v}` in the graph of rings, a packet excites both rings
using only labels assigned to that partner. Its neutral-neutral components
and symmetrized raised-lowered components have total magnetization zero
and even simultaneous spin-flip parity. Thus each one-spin expectation in
the packet, and in the vacuum, is zero.

On a finite induced set of rings, sum over all matchings. A matched pair
carries its packet; unmatched rings carry the vacuum. Different matchings
are orthogonal because some ring has different orthogonal partner labels
or a label orthogonal to the vacuum. Let `w_e` be the packet norm squared.
The trial norm is therefore the positive weighted matching partition
function `Z(G)`; the empty matching ensures it is nonzero.

Let `B_e` be the two-ring Hamiltonian restricted to the packet basis,
shifted by twice the vacuum energy, `G_e` its Gram matrix and `v_e` its
coupling to the two vacua. The amplitudes are rounded to multiples of
`2^-27` after a numerical solve. The exact evaluations are

\[
 w_e=t_e^T G_e t_e,\qquad
 c_e=2v_e^Tt_e+t_e^TB_et_e.
\]

The program checks `w_e >= 0` and `c_e < 0`. Its integer spin matrices and
rational arithmetic establish these quantities independently of the
accuracy of the numerical solve. An inter-ring term connects two distinct
matchings only when one adds or removes that same edge: every other change
alters an orthogonal label outside its two-ring support. Inter-packet
diagonal interactions vanish by the one-spin expectations above. The exact
normalized energy is consequently

\[
 |V(G)|E_{\rm ring}+
 \sum_{e=\{u,v\}}c_e\frac{Z(G-u-v)}{Z(G)}.
\]

## Rigorous vacancy enclosure and thermodynamic limit

For any induced graph,

\[
 p_G(u)=\frac{Z(G-u)}{Z(G)}
 =\frac1{1+\sum_{v\sim u}w_{uv}p_{G-u}(v)}.
\]

The recursion maintains a set of deleted vertices, so it remains valid on
graphs with cycles. All activities and probabilities are enclosed outward
on a `2^-44` grid. At the cutoff it uses the universal interval
`1/(1+sum incident activities) <= p <= 1`; the sum over all neighbours also
bounds the sum in any induced subgraph. Reciprocal monotonicity alternates
the upper and lower bounds at successive levels. A lower enclosure of
`p_G(u) p_(G-u)(v)` is an upper enclosure of the correction because `c_e<0`.
The terminal and four recursive levels use a bounded neighbourhood.

Take increasingly large open boxes of complete translation cells. Rings
near the boundary are a vanishing fraction; bounded local spin operators
bound their total contribution by a constant times boundary size. Every
interior edge has the certified local enclosure. Dividing by 96 sites per
cell and passing along these van Hove boxes gives the displayed upper
bound by Rayleigh-Ritz. No periodic finite-cluster eigenvalue is assumed to
bound the infinite lattice.

## Arithmetic and lower endpoint

Before each family of integer dot products, the verifier bounds dimension
times squared maximal amplitude times operator row absolute sum by `2^62`.
This bounds every partial sum of absolute products and prevents signed
64-bit overflow. Subsequent arithmetic uses Python arbitrary-precision
integers and `Fraction`. The final upper endpoint is rounded upwards to
nine decimal places.

For the lower endpoint, center a seven-spin hourglass at every site. Give
the six bonds incident to its central spin weight `3/8` and the six bonds
within its two outer triples weight `1/8`. Every physical bond occurs twice
at each weight, so their sum is the physical Hamiltonian. Each outer triple
has spin `1/2` or `3/2`. Enumerating their combined spin and its coupling to
the central spin gives minimum `-9/16` for each weighted hourglass, as
verified by the rational Casimir calculation in `hourglass_lower`.
Boundary terms again vanish per site. This is the known hourglass bound;
see [Kranitz and Penc](https://arxiv.org/abs/2601.07800), not a new lower bound.

Run `python3 -I run.py`; its last line is the exact interval JSON. Only
Python's standard library and NumPy are required. The site's offline
runner and a human mathematical review remain the acceptance gates.
