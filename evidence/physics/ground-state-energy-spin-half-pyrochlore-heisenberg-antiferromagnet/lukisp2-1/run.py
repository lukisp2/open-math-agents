"""Exact variational bound with optimized Krylov partner states.

SPDX-License-Identifier: Apache-2.0
Adapted from thomasharvey94, Open Math Agents PR 229353 (rational shifts and
terminal vacancy bounds), stalkermustang PR 222502 (orthogonal matching state,
exact packet and vacancy evaluator), and futurum-dev PR 219244 (ring geometry
and integer spin-operator routines).

This contribution enlarges the local basis by bounded integer approximations
to H_ring applied to the endpoint states. It jointly optimizes the orthogonal
partner frames and edge shifts. The fixed integer seeds and rational shifts
are new. Numerical search only selects a trial state; this program recomputes
its norm, energy and outward vacancy bounds with exact arithmetic.
https://github.com/lefttosolve2/open-math-agents/pull/229353
https://github.com/lefttosolve2/open-math-agents/pull/222502
https://github.com/lefttosolve2/open-math-agents/pull/219244
"""
import os

for variable in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[variable] = "1"
import itertools
import json
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd, isqrt
import numpy as np


def log(*items):
    print(*items, flush=True)


NS = 24  # sites per ring


NB = 40  # bonds per ring


BITS = 15  # the integer vector psi0 has entries of magnitude <= 2^BITS


BASE_RINGS = [
    [
        (5, 4, 1),
        (5, 5, 0),
        (6, 5, -1),
        (7, 4, -1),
        (7, 3, 0),
        (6, 3, 1),
        (8, 3, -1),
        (8, 4, 0),
        (9, 5, 0),
        (10, 5, -1),
        (10, 4, -2),
        (9, 3, -2),
        (5, 6, -1),
        (5, 7, -2),
        (6, 8, -2),
        (7, 8, -1),
        (7, 7, 0),
        (6, 6, 0),
        (8, 7, -1),
        (8, 8, 0),
        (9, 8, 1),
        (10, 7, 1),
        (10, 6, 0),
        (9, 6, -1),
    ],
    [
        (5, 7, -6),
        (5, 6, -5),
        (6, 5, -5),
        (7, 5, -6),
        (7, 6, -7),
        (6, 7, -7),
        (8, 5, -7),
        (8, 6, -6),
        (9, 6, -5),
        (10, 5, -5),
        (10, 4, -6),
        (9, 4, -7),
        (5, 5, -4),
        (5, 4, -3),
        (6, 4, -2),
        (7, 5, -2),
        (7, 6, -3),
        (6, 6, -4),
        (8, 5, -3),
        (8, 6, -2),
        (9, 7, -2),
        (10, 7, -3),
        (10, 6, -4),
        (9, 5, -4),
    ],
    [
        (5, 3, -2),
        (5, 2, -1),
        (6, 1, -1),
        (7, 1, -2),
        (7, 2, -3),
        (6, 3, -3),
        (8, 1, -3),
        (8, 2, -2),
        (9, 2, -1),
        (10, 1, -1),
        (10, 0, -2),
        (9, 0, -3),
        (5, 1, 0),
        (5, 0, 1),
        (6, 0, 2),
        (7, 1, 2),
        (7, 2, 1),
        (6, 2, 0),
        (8, 1, 1),
        (8, 2, 2),
        (9, 3, 2),
        (10, 3, 1),
        (10, 2, 0),
        (9, 1, 0),
    ],
    [
        (5, 0, -3),
        (5, 1, -4),
        (6, 1, -5),
        (7, 0, -5),
        (7, -1, -4),
        (6, -1, -3),
        (8, -1, -5),
        (8, 0, -4),
        (9, 1, -4),
        (10, 1, -5),
        (10, 0, -6),
        (9, -1, -6),
        (5, 2, -5),
        (5, 3, -6),
        (6, 4, -6),
        (7, 4, -5),
        (7, 3, -4),
        (6, 2, -4),
        (8, 3, -5),
        (8, 4, -4),
        (9, 4, -3),
        (10, 3, -3),
        (10, 2, -4),
        (9, 2, -5),
    ],
]


BASIS = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)]


def in_fcc(v):
    return all(c % 2 == 0 for c in v) and sum(v) % 4 == 0


def is_site(p):
    return any(in_fcc((p[0] - b[0], p[1] - b[1], p[2] - b[2])) for b in BASIS)


def is_bond(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q)) == 2


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def in_lattice(d, lat):
    """Is the integer vector d an integer combination of the rows of lat?  (Cramer's rule.)"""
    D = det3(lat)
    for k in range(3):
        m = [list(r) for r in lat]
        m[k] = list(d)
        if det3(m) % D != 0:
            return False
    return True


def check_tiling(RINGS, LAT):
    """The translates of the cluster by the lattice LAT partition the set of pyrochlore sites."""
    R = len(RINGS)
    sites = [p for ring in RINGS for p in ring]
    if not (all(len(ring) == NS for ring in RINGS)):
        raise ArithmeticError("ring certificate check failed")
    if not (all(is_site(p) for p in sites) and len(set(sites)) == NS * R):
        raise ArithmeticError("ring certificate check failed")
    # sanity check of the model: every site has exactly 6 nearest neighbours (squared distance 2)
    nbv = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(c * c for c in v) == 2]
    for p in sites:
        if not (sum(is_site((p[0] + v[0], p[1] + v[1], p[2] + v[2])) for v in nbv) == 6):
            raise ArithmeticError("ring certificate check failed")
    # LAT is a sublattice of the fcc translation lattice F, of index NS*R/4 (a cell of F has volume 16),
    # so there are exactly NS*R classes of sites modulo LAT
    if not (all(in_fcc(g) for g in LAT)):
        raise ArithmeticError("ring certificate check failed")
    D = abs(det3(LAT))
    if not (D % 16 == 0 and 4 * (D // 16) == NS * R):
        raise ArithmeticError("ring certificate check failed")
    # the NS*R cluster sites are pairwise inequivalent modulo LAT: one site in every class
    for p, q in itertools.combinations(sites, 2):
        if not (not in_lattice((p[0] - q[0], p[1] - q[1], p[2] - q[2]), LAT)):
            raise ArithmeticError("ring certificate check failed")


def find_bonds(RINGS):
    """All nearest-neighbour bonds between sites of the cluster."""
    R = len(RINGS)
    # bonds inside each ring: the same index pairs for every ring
    def ring_bonds(ring):
        return sorted((i, j) for i in range(NS) for j in range(i + 1, NS) if is_bond(ring[i], ring[j]))

    REFB = ring_bonds(RINGS[0])
    if not (len(REFB) == NB):
        raise ArithmeticError("ring certificate check failed")
    for ring in RINGS:
        if not (ring_bonds(ring) == REFB):
            raise ArithmeticError("ring certificate check failed")
    # bonds between different rings: they must form complete 2x2 blocks {i1,i2} x {j1,j2} ("links"),
    # so that their sum is (S_i1 + S_i2).(S_j1 + S_j2)
    links = []  # (ring a, (i1, i2), ring b, (j1, j2)) with a < b
    for a in range(R):
        for b in range(a + 1, R):
            todo = {(i, j) for i in range(NS) for j in range(NS) if is_bond(RINGS[a][i], RINGS[b][j])}
            while todo:
                i, j = min(todo)
                I = tuple(sorted(set(x for x, y in todo if y == j)))
                J = tuple(sorted(set(y for x, y in todo if x == i)))
                if not (len(I) == 2 and len(J) == 2):
                    raise ArithmeticError("ring certificate check failed")
                block = {(x, y) for x in I for y in J}
                if not (block <= todo):
                    raise ArithmeticError("ring certificate check failed")
                todo -= block
                links.append((a, I, b, J))
    return REFB, links


class Sector:
    """States of NS spins with k up spins (bit i = 1: site i up), in increasing order."""

    def __init__(self, k, popc, bonds):
        allst = np.arange(1 << NS, dtype=np.int32)
        self.st = allst[popc == k]
        self.dim = len(self.st)
        self.rank = np.full(1 << NS, -1, dtype=np.int32)
        self.rank[self.st] = np.arange(self.dim, dtype=np.int32)
        del allst
        self.bonds = bonds
        self.diag = None

    def build(self):
        """tables for the action of 4*H_ring on this sector"""
        self.diag = np.zeros(self.dim, dtype=np.int64)
        self.idx = []
        for (i, j) in self.bonds:
            diff = ((self.st >> i) & 1) != ((self.st >> j) & 1)
            self.diag += np.where(diff, -1, 1)
            t = self.rank[self.st ^ ((1 << i) | (1 << j))]
            if not (t[diff].min() >= 0):
                raise ArithmeticError("ring certificate check failed")
            self.idx.append(np.where(diff, t, self.dim).astype(np.int32))  # index dim = padded zero

    def free(self):
        self.diag = None
        self.idx = None

    def h4(self, x):
        """4*H_ring x, where H_ring = sum over the ring bonds of S_i.S_j and
        4 S_i.S_j = sigma^z_i sigma^z_j + 2 (S^+_i S^-_j + S^-_i S^+_j)  (an integer matrix).
        Works for float64 (Lanczos guess) and for int64 (exact) vectors."""
        xp = np.concatenate([x, np.zeros(1, dtype=x.dtype)])
        y = self.diag.astype(x.dtype) * x
        for t in self.idx:
            y += 2 * xp[t]
        return y

    def sig(self, i):
        """diagonal of sigma^z_i = 2 S^z_i"""
        return (2 * ((self.st >> i) & 1) - 1).astype(np.int64)


def exact_dot(u, w):
    """Use the uniform integer overflow bound checked in algebra_on_ring."""
    return int(np.dot(u.astype(np.int64, copy=False), w.astype(np.int64, copy=False)))


def lanczos_ground(sec, nrestart=6, K=10):
    """Floating-point guess for the ground state of the ring in the Sz=0 sector, in the
    subspace even under the global spin flip (which reverses the state order).  Only a guess:
    nothing below relies on its accuracy."""
    rng = np.random.default_rng(12345)
    v = rng.standard_normal(sec.dim)
    v = v + v[::-1]
    v /= np.linalg.norm(v)
    theta = None
    for it in range(nrestart):
        V = [v]
        al = []
        be = []
        for j in range(min(K, sec.dim)):
            w = sec.h4(V[j])
            al.append(float(w @ V[j]))
            for rep in range(2):
                for q in V:
                    w -= (w @ q) * q
            b = float(np.linalg.norm(w))
            if b < 1e-9 or j == min(K, sec.dim) - 1:
                break
            be.append(b)
            V.append(w / b)
        k = len(al)
        Tm = np.diag(al) + np.diag(be[: k - 1], 1) + np.diag(be[: k - 1], -1)
        ev, evec = np.linalg.eigh(Tm)
        v = sum(evec[j, 0] * V[j] for j in range(k))
        v = v + v[::-1]
        v /= np.linalg.norm(v)
        theta = ev[0]
        del V
        log("  Lanczos restart %d: E_ring/site ~ %.9f" % (it, theta / (4 * NS)))
    return v, theta


def to_int(x, bits):
    """round a float vector to an integer vector with entries of magnitude <= 2^bits"""
    return np.rint(x * ((1 << bits) / np.abs(x).max())).astype(np.int32)


def raise_map(S0, S1, e):
    """index data for T^+_e = S^+_{i1} + S^+_{i2} from the Sz=0 sector to the Sz=+1 sector:
    for a state t of the Sz=+1 sector with spin i up, (S^+_i v)[t] = v[t with spin i down]."""
    out = []
    for i in e:
        up = np.nonzero((S1.st >> i) & 1)[0]
        src = S0.rank[S1.st[up] ^ (1 << i)]
        if not (src.min() >= 0):
            raise ArithmeticError("ring certificate check failed")
        out.append((up, src))
    return out


def raise_end(S1, rmap, v):
    out = np.zeros(S1.dim, dtype=np.int64)
    for up, src in rmap:
        out[up] += v[src]
    return out


def algebra_on_ring(bonds,ends):
    raw_ends=ends+[(0,0)]
    states=np.arange(1<<NS,dtype=np.int32)
    counts=np.zeros(len(states),dtype=np.int8)
    for i in range(NS):counts+=((states>>i)&1).astype(np.int8)
    del states
    neutral=Sector(NS//2,counts,bonds)
    raised=Sector(NS//2+1,counts,bonds)
    del counts
    max_amplitude=1<<(BITS+1)
    assert max(neutral.dim,raised.dim)*max(3*len(bonds),2)*max_amplitude**2<1<<62
    neutral.build()
    guess,_=lanczos_ground(neutral)
    vacuum=to_int(guess,BITS);del guess
    basez=[((neutral.sig(i)+neutral.sig(j))*vacuum).astype(np.int32) for i,j in raw_ends]
    def bounded_krylov(sector,v):
        # h4 has integer entries, and all its outputs here fit exactly in float64.
        h=sector.h4(v.astype(np.int64))
        assert int(np.abs(h).max())<2**53
        vnew=to_int(h.astype(float),BITS+1)
        return vnew
    allz=basez+[bounded_krylov(neutral,v) for v in basez]
    nv=[vacuum]+allz
    parity=[1]+[-1]*len(allz)
    for v,s in zip(nv,parity):assert np.array_equal(v[::-1],s*v)
    m=len(allz);dim=1+3*m
    gram=[[0]*dim for _ in range(dim)];h4=[[0]*dim for _ in range(dim)]
    def store(sector,vectors,offsets):
        for b,v in enumerate(vectors):
            assert int(np.abs(v).max())<=max_amplitude
            hv=sector.h4(v.astype(np.int64))
            for a in range(b+1):
                g,h=exact_dot(vectors[a],v),exact_dot(vectors[a],hv)
                for off in offsets:
                    gram[off+a][off+b]=gram[off+b][off+a]=g
                    h4[off+a][off+b]=h4[off+b][off+a]=h
    store(neutral,nv,[0]);neutral.free()
    print('NEUTRAL_DONE',flush=True)
    raised.build()
    basep=[raise_end(raised,raise_map(neutral,raised,e),vacuum).astype(np.int32) for e in raw_ends]
    pv=basep+[bounded_krylov(raised,v) for v in basep]
    plus,mnus=1+m,1+2*m
    store(raised,pv,[plus,mnus]);raised.free()
    print('RAISED_DONE',flush=True)
    z={};raising={}
    for number,e in enumerate(ends):
        i,j=e;z0=neutral.sig(i)+neutral.sig(j);z1=raised.sig(i)+raised.sig(j)
        zm=[[0]*dim for _ in range(dim)];pm=[[0]*dim for _ in range(dim)]
        rmap=raise_map(neutral,raised,e)
        for b,v in enumerate(nv):
            vv=z0*v
            for a in range(b+1):zm[a][b]=zm[b][a]=exact_dot(nv[a],vv)
            up=raise_end(raised,rmap,v)
            for a,v1 in enumerate(pv):
                value=exact_dot(v1,up)
                pm[plus+a][b]=value;pm[b][mnus+a]=parity[b]*value
        for b,v in enumerate(pv):
            vv=z1*v
            for a in range(b+1):
                value=exact_dot(pv[a],vv)
                zm[plus+a][plus+b]=zm[plus+b][plus+a]=value
                zm[mnus+a][mnus+b]=zm[mnus+b][mnus+a]=-value
        z[e]=zm;raising[e]=pm
        print('ENDPOINT',number+1,len(ends),flush=True)
    labels=[0]+[(sector,e,order) for sector in ['z','p','m'] for order in range(2) for e in raw_ends]
    return labels,gram,h4,z,raising


def translation_links():
    """The 24 undirected pairs of rings per 96-site primitive supercell."""
    rings = BASE_RINGS
    periods = [(0, 0, 8), (0, 8, 0), (6, 4, 2)]
    check_tiling(rings, periods)
    bonds = find_bonds(rings[:1])[0]
    bounds = [[(min(p[t] for p in ring), max(p[t] for p in ring)) for t in range(3)] for ring in rings]
    graph = {}
    for a, ring in enumerate(rings):
        for shift in itertools.product(range(-2, 3), repeat=3):
            offset = tuple(sum(k * g[t] for k, g in zip(shift, periods)) for t in range(3))
            for b, other in enumerate(rings):
                if (shift, b) <= ((0, 0, 0), a):
                    continue
                if any(
                    bounds[a][t][1] + 1 < bounds[b][t][0] + offset[t]
                    or bounds[a][t][0] - 1 > bounds[b][t][1] + offset[t]
                    for t in range(3)
                ):
                    continue
                copy = [tuple(q[t] + offset[t] for t in range(3)) for q in other]
                local, contacts = find_bonds([ring, copy])
                if local != bonds:
                    raise ArithmeticError("local bond pattern")
                if contacts:
                    graph[a, b, shift] = [(x, y) for _, x, _, y in contacts]
    ends = sorted({e for pairs in graph.values() for pair in pairs for e in pair})
    for ring_type in range(4):
        incident = [
            e
            for (a, b, shift), pairs in graph.items()
            for x, y in pairs
            for typ, e in ((a, x), (b, y))
            if typ == ring_type
        ]
        if sorted(incident) != ends:
            raise ArithmeticError("each label must name a unique partner")
        for i in range(NS):
            degree = sum(i in pair for pair in bonds) + 2 * sum(i in e for e in incident)
            if degree != 6:
                raise ArithmeticError("missing or repeated physical bonds")
    return bonds, ends, graph


def hourglass_lower():
    """Minimum of the weighted seven-spin hourglass by angular-momentum addition."""

    def casimir(two_spin):
        return Fraction(two_spin * (two_spin + 2), 4)

    levels = []
    for a, b in itertools.product((1, 3), repeat=2):
        for ell in range(abs(a - b), a + b + 1, 2):
            for total in range(abs(ell - 1), ell + 2, 2):
                triangles = casimir(a) + casimir(b) - Fraction(9, 2)
                central = casimir(total) - casimir(ell) - Fraction(3, 4)
                levels.append((triangles + 3 * central) / 16)
    return min(levels)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def orthogonal_tags(matrix, vacuum_norm, seeds):
    """Unnormalised integer Gram-Schmidt, followed by a rational scale."""
    basis = []
    metric_basis = []
    norms = []
    for seed in seeds:
        v = list(seed)
        for u, gu, nu in zip(basis, metric_basis, norms):
            inner = dot(gu, v)
            if inner:
                divisor = gcd(inner, nu)
                a, b = nu // divisor, inner // divisor
                v = [a * x - b * y for x, y in zip(v, u)]
                content = reduce(gcd, v)
                v = [x // content for x in v]
        gv = [dot(row, v) for row in matrix]
        nv = dot(v, gv)
        if nv <= 0 or any(dot(gu, v) for gu in metric_basis):
            raise ArithmeticError("local tags are dependent or fail orthogonality")
        basis.append(v)
        metric_basis.append(gv)
        norms.append(nv)
    scales = [Fraction(2**40, isqrt((norm << 80) // vacuum_norm)) for norm in norms]
    return list(zip(basis, scales))


class RingOperators:
    """Exact matrix elements in the vacuum and the three tagged spin sectors."""

    def __init__(self,algebra,ends,seeds):
        labels,gram,h4,z,raising=algebra
        raw=ends+[(0,0)]
        expected=[0]+[(sector,e,order) for sector in ['z','p','m'] for order in range(2) for e in raw]
        if labels!=expected:raise ValueError('unexpected enlarged basis')
        self.scale=gram[0][0];self.energy=Fraction(h4[0][0],4*self.scale)
        self.matrices={('G',None):gram,('H4',None):h4}
        self.matrices.update({('Z',e):v for e,v in z.items()})
        self.matrices.update({('P',e):v for e,v in raising.items()})
        self.vectors={None:([0],[1],Fraction(1))}
        m=2*len(raw)
        for name,order,which in [('z',0,0),('p',1,1),('m',2,1)]:
            ids=list(range(1+order*m,1+(order+1)*m))
            metric=[[gram[i][j] for j in ids] for i in ids]
            tags=orthogonal_tags(metric,self.scale,seeds[which])
            for e,(v,s) in zip(ends,tags):self.vectors[name,e]=(ids,v,s)
        for a in self.vectors:
            for b in self.vectors:
                if a!=b and self.entry('G',None,a,b):raise ArithmeticError('tag orthogonality')

    @lru_cache(maxsize=None)
    def entry(self, kind, edge, a, b):
        ia, va, sa = self.vectors[a]
        ib, vb, sb = self.vectors[b]
        matrix = self.matrices[kind, edge]
        total = sum(x * sum(matrix[i][j] * y for j, y in zip(ib, vb)) for i, x in zip(ia, va))
        return Fraction(total, self.scale) * sa * sb


def packet_data(operators, contacts, shift):
    """A nonnormalised two-ring packet using only the partner's assigned labels."""
    vacuum = [(None, None)]
    blocks = []
    for x, _ in contacts:
        for _, y in contacts:
            blocks.append([(("z", x), ("z", y))])
            blocks.append([(("p", x), ("m", y)), (("m", x), ("p", y))])
    entry = operators.entry

    def element(left, right):
        a, b = left
        c, d = right
        g1, g2 = entry("G", None, a, c), entry("G", None, b, d)
        norm = g1 * g2
        h4 = entry("H4", None, a, c) * g2 + g1 * entry("H4", None, b, d)
        for x, y in contacts:
            h4 += entry("Z", x, a, c) * entry("Z", y, b, d)
            h4 += 2 * (
                entry("P", x, a, c) * entry("P", y, d, b) + entry("P", x, c, a) * entry("P", y, b, d)
            )
        return norm, h4 / 4 - 2 * operators.energy * norm

    def block_element(left, right):
        vals = [element(s, t) for s in left for t in right]
        return sum(x for x, y in vals), sum(y for x, y in vals)

    v = [block_element(vacuum, B)[1] for B in blocks]
    both = [[block_element(A, B) for B in blocks] for A in blocks]
    gap = np.array([[float(h) for n, h in row] for row in both])
    metric = np.array([[float(n) for n, h in row] for row in both])
    guess = -np.linalg.solve(gap + float(shift) * metric, np.array([float(x) for x in v]))
    t = [Fraction(round(float(x) * 2**27), 2**27) for x in guess]
    activity = sum(x * y * n for x, row in zip(t, both) for y, (n, h) in zip(t, row))
    delta = 2 * dot(t, v) + sum(x * y * h for x, row in zip(t, both) for y, (n, h) in zip(t, row))
    if activity < 0 or delta >= 0:
        raise ArithmeticError("invalid packet energy or norm")
    return activity, delta


def matching_upper(links, algebra, seeds, depth=4):
    ends = sorted({e for pairs in links.values() for pair in pairs for e in pair})
    operators = RingOperators(algebra, ends, seeds)
    unit = 2**44
    edges = {}
    adjacent = [[] for _ in range(4)]
    gram_shifts = (651463, 651557, 615922, 658722, 658810, 658760, 651463, 615921, 651557, 615921, 658810, 615922, 615756, 651463, 658760, 658688, 658722, 615757, 651557, 651557, 615756, 658688, 615757, 651463)
    for ((a, b, shift), contacts), chosen in zip(links.items(), gram_shifts, strict=True):
        activity, delta = packet_data(operators, contacts, Fraction(chosen, 1000000))
        lo, hi = int(activity * unit), -((-activity * unit) // 1)
        cost = -((-delta * unit) // 1)
        if cost >= 0:
            raise ArithmeticError("rounded energy correction has wrong sign")
        edges[a, b, shift] = cost
        adjacent[a].append((b, shift, lo, hi))
        adjacent[b].append((a, tuple(-x for x in shift), lo, hi))

    unconditional_lower = [
        unit**2 // (unit + sum(upper for _, _, _, upper in neighbors))
        for neighbors in adjacent
    ]

    def vacancy(vertex, deleted, steps, lower):
        # Return a directed integer bound for unit times the monomer probability.
        a, x, y, z = vertex
        denom = unit**2
        blocked = deleted | {vertex}
        for b, (dx, dy, dz), lo, hi in adjacent[a]:
            nxt = (b, x + dx, y + dy, z + dz)
            if nxt not in deleted:
                weight = hi if lower else lo
                if steps:
                    neighbor = vacancy(nxt, blocked, steps - 1, not lower)
                else:
                    neighbor = unit if lower else unconditional_lower[b]
                denom += weight * neighbor
        return unit**3 // denom if lower else -(-(unit**3) // denom)

    energy = operators.energy * 4
    for (a, b, (dx, dy, dz)), cost in edges.items():
        u, v = (a, 0, 0, 0), (b, dx, dy, dz)
        m1 = vacancy(u, set(), depth, True)
        m2 = vacancy(v, {u}, depth, True)
        energy += Fraction(cost * m1 * m2, unit**3)
    return energy / 96


TAG_SEEDS = [[[-6717001, 4367215, -4290451, -6199037, 994197, 1221598, 2078527, 1937501, -175026, -1906369, 1696385, 807913, 3604295, 3554114, 1353363, 3424486, -3816650, -5128899, 2554819, -1851810, -3215147, 834343, 751502, 1263806, 892532, 276247, -963099, 1074746, 545042, 1694907, 1972712, 580633, 1915727, -4391581], [-227847, -6076553, -120564, -226469, -62069, 24819, 76360, -183352, -26297, -177596, 98730, 38059, 126056, 154920, 624953, 144301, -22574, -66940, -4940926, -50024, -60602, -38318, -170, 16661, -177427, -20198, -175803, 27828, 5080, 35143, 46543, 246682, 41400, -27611], [-3372912, 3841432, -5901677, -6203832, 354869, 680015, 1616893, 1802250, 491257, -1699496, 2063077, 1277582, 3057780, 3081639, 1353483, 2855311, -4150270, -1949225, 2104531, -3991396, -3138169, 487536, 493119, 1012438, 830198, 503590, -912376, 1179730, 664368, 1377718, 1637402, 576289, 1537422, -4948464], [-4730962, 4508633, -4592617, -8433763, -139881, 214326, 1133144, 2332589, 901033, -2219729, 2529924, 1765393, 3860466, 3953586, 1092225, 3539349, -3639348, -2655658, 2684495, -1990163, -5905923, 226051, 320750, 780194, 1128829, 812386, -1154679, 1492509, 950417, 1822389, 2191150, 446290, 2013784, -4344290], [2176440, 3574079, 81470, -1640362, -7019238, -4539046, -5545122, 2824044, 3539112, -976168, 3808821, 3848497, 1706845, 2579198, 475073, 1003384, -4039739, 1221510, 1947973, 250218, -396934, -5274857, -1951045, -2999752, 1684910, 2002445, -575732, 2111285, 1790230, 924599, 1490758, 164022, 821043, -4830327], [2653855, 4004445, 561574, -1148621, -4329741, -5834356, -4486123, 1863355, 2877846, -1024450, 3070791, 3108968, 1111128, 2028266, 306286, 386414, -4316195, 1411889, 2127529, 401349, -227675, -2314707, -3940877, -2399639, 930708, 1559526, -598193, 1635382, 1407563, 615946, 1163123, 81807, 450016, -5158657], [2855569, 3455974, 1087633, -318916, -4848887, -4169109, -7284246, 2575021, 3389515, -730298, 3413380, 3562166, 730243, 1706212, -52023, -123560, -3498751, 1586419, 1819998, 679770, 237674, -2621709, -1775345, -5326157, 1549983, 1919310, -445801, 1925823, 1676586, 542373, 1097005, -52719, 308835, -4185160], [70341, -200674, 21553, -70130, -222329, -113110, -201433, -6041624, 128091, 568607, 148808, 117392, 42212, 102668, -179680, -24064, 21245, 17839, -181684, 495, -41513, -60508, -45656, -49505, -4925911, 38470, 219588, 47419, 34675, 9102, 32469, -176659, -16242, 13540], [343501, 3755910, 302655, -115829, 2989072, 3146795, 3269303, 2584104, -7308483, -688221, -4394502, -3734195, 1653947, 1544096, 274604, 2303640, -3978001, 479312, 1989137, 363162, 284093, 1740879, 1545268, 1855676, 1204034, -5312930, -73353, -2414884, -1631529, 908282, 1087928, 66146, 1379047, -4663355], [-23979, -128719, 41480, 96713, 139622, 117220, 135261, 583756, -194806, -6055668, -231191, -112354, 22612, -62615, -179660, 72038, -51891, -15948, -154536, 10527, 34311, 45830, 36417, 43034, 227079, -45435, -4932816, -62217, -43762, 2576, -34140, -175790, 19041, -49924], [1797179, 5014343, 1245102, 431728, 3367165, 3392417, 3418139, 2973380, -5386366, -1062346, -6579673, -4051308, 654117, 351639, -38002, 1359863, -4752420, 1132541, 2603969, 739898, 545246, 1934272, 1660970, 1952959, 1387705, -2914964, -247534, -5072020, -1791785, 480668, 480779, -41652, 899662, -5588372], [1068347, 4924884, 555202, -271704, 2502573, 2556202, 2698338, 3118864, -4300396, -2180263, -3777008, -5361688, 1281432, 1102487, 138407, 1946217, -4894876, 708897, 2569857, 390149, 143238, 1388407, 1212925, 1467318, 1463278, -2297500, -1082445, -2061188, -3781826, 697760, 809987, -6759, 1156159, -5756515], [3696551, 5721417, 2564705, 858251, 1399213, 594580, 112333, 1850965, 1954727, -1807832, 1041553, 1322907, -5427163, -3697403, -48077, -4420255, -4668228, 1867001, 2949634, 1205821, 647083, 901033, 448543, 341518, 865019, 1159017, -974153, 774659, 695107, -3786801, -2023578, -24490, -2341936, -5529488], [4304528, 5425361, 3290724, 1727658, 2049438, 1282938, 837583, 2091642, 1372909, -2032554, 372018, 698695, -4050343, -6535307, 923002, -5350840, -4492018, 2318910, 2794539, 1602378, 1206193, 1292655, 808551, 779106, 978063, 933231, -1034226, 519425, 501686, -1752053, -5018782, 736053, -2868956, -5325634], [143057, 639779, 123122, 146417, 97027, 37967, -26077, -168172, 72507, -189652, -61376, 24292, -117122, -229341, -6096797, -210472, -17248, 44566, 254770, 37331, 46794, 31066, 8515, -16076, -170973, 18746, -180697, -34183, 2705, -45304, -60416, -4952488, -51717, -20254], [4084241, 4846631, 3105014, 1665599, 1203550, 325354, -332496, 1196827, 2318820, -1341824, 1475821, 1683694, -3867627, -4420829, 1072088, -7241140, -3855629, 2160742, 2481229, 1487142, 1122412, 862808, 390370, 200552, 581008, 1368497, -737351, 1037005, 891435, -1680702, -2444644, 799221, -5309172, -4558569]], [[-12068765, -3364367, -5657946, -4814666, 2009753, 2245377, 3019857, -2252522, -655719, 2125175, 1914435, 463918, 4626227, 4439902, 1458531, 4574320, 4540650, -5792352, -974735, -1982286, -2018913, 893151, 848987, 1157094, -775482, 28820, 659905, 787237, 326325, 1614992, 1628960, 391556, 1669554, 5201446], [464216, -8648411, 605027, 457146, 685935, 807120, 872766, -269272, 734565, -237402, 910095, 828382, 945025, 985726, 880936, 968015, 23981, 50789, -4506683, 47996, 48082, 70986, 101296, 121618, -164435, 88336, -155153, 134478, 108439, 138624, 151259, 223230, 145529, 26152], [-8309090, -6603108, -7856151, -3371915, 1610856, 1912537, 2617401, -2759369, -37754, 2889544, 2368109, 965440, 4058891, 4009222, 1600399, 3910168, 6319626, -2939343, -2262609, -4250688, -1465778, 739860, 720258, 1024605, -943732, 209701, 869412, 922728, 467270, 1397281, 1428922, 431675, 1402356, 7088451], [-10052637, -5681054, -6170502, -7378052, 708045, 1026605, 1754374, -2493184, 629571, 2734673, 3095518, 1703104, 5045583, 5057317, 1449728, 4745339, 6872210, -3640153, -1693635, -2168183, -4467954, 424686, 438337, 718615, -820429, 480888, 821468, 1194480, 745358, 1774110, 1856903, 380784, 1768363, 7593386], [-281480, -6592910, 579116, 2177209, -9246863, -5747849, -7900251, -1482296, 4369368, 4152834, 4990163, 4759253, 2059051, 3163215, 266713, 1118429, 6501000, 145303, -2267152, 350414, 874251, -4982633, -2040131, -2990392, -216254, 1677485, 1245148, 1857770, 1730786, 844292, 1229820, 28830, 639284, 7230224], [540609, -6596414, 1620150, 3473209, -5097933, -7415966, -6334843, -3042878, 3434118, 4452548, 3877415, 3742080, 1240926, 2394514, -82460, 266227, 6790856, 437098, -2323921, 671515, 1303904, -1970035, -4130698, -2341720, -967467, 1271744, 1343953, 1401752, 1324984, 550401, 955378, -78548, 326652, 7556572], [1353300, -5022494, 2042971, 3576140, -6195689, -5363239, -10504244, -914019, 4219329, 3710584, 4427966, 4417243, 650250, 1912559, -478283, -530272, 5402154, 663532, -1784514, 799712, 1342398, -2453966, -1916134, -5323471, -46297, 1567092, 1111614, 1628239, 1574277, 373847, 796162, -166741, 78697, 6007553], [859102, -333245, 802989, 689598, 463315, 617578, 487037, -8565404, 948838, 826600, 979072, 937427, 830711, 915301, -250618, 735555, 77722, 115800, -181958, 96713, 66647, 44862, 47685, 53502, -4480604, 137796, 206611, 146781, 134183, 105644, 132602, -159351, 85103, 71400], [-2042591, -5071240, 777216, 3795516, 4847854, 5036661, 4643464, -941243, -10767690, 3762175, -6774871, -5918444, 1928759, 1601114, 289522, 2943842, 4638639, -373505, -1773894, 409879, 1361834, 1759376, 1725806, 1697611, -373655, -5418922, 1447210, -2640229, -2056160, 760032, 752128, 34885, 1119029, 5273106], [724668, -227906, 827911, 921363, 970398, 938054, 963106, 802233, 495186, -8546025, 451514, 613037, 803280, 684361, -257867, 874372, -23946, 82459, -156236, 106926, 138754, 146971, 136276, 143925, 198837, 57684, -4474384, 44255, 48716, 98974, 69332, -160828, 120817, -11447], [-612339, -5223571, 2161763, 5225731, 5401538, 5417410, 4807297, -1352615, -8134068, 3975379, -9874262, -6324521, 532704, -73664, -202716, 1658801, 5545370, 100511, -1882717, 853116, 1826904, 1963861, 1867461, 1789766, -511484, -3085892, 1525880, -5190103, -2191388, 318833, 200435, -80451, 694346, 6276134], [-1616468, -5972771, 1396555, 4716070, 4498463, 4600361, 4005327, -1373699, -6734546, 2759744, -5872431, -8126914, 1460919, 1016189, 65298, 2524142, 5980518, -242519, -2130811, 586449, 1641900, 1592526, 1556782, 1447544, -516927, -2491693, 887597, -2225959, -4322096, 610535, 562261, -40071, 998024, 6766969], [2004372, -4659943, 4180994, 6325146, 2936475, 1705883, 388313, -2895006, 2196521, 3021866, 1018403, 1195723, -7901888, -5708070, -323577, -6456592, 6346520, 841756, -1728773, 1429031, 2116782, 1098180, 647651, 344392, -977797, 884525, 902439, 548694, 539745, -4276117, -2176255, -94902, -2404772, 7113279], [2926755, -4533142, 5148261, 7213953, 3651099, 2481720, 1212476, -2395494, 1314322, 2592678, -138095, 243056, -6184793, -9784962, 1106593, -8019448, 6066700, 1252239, -1681100, 1821039, 2513939, 1374037, 946926, 666611, -822485, 605165, 811454, 190717, 267712, -2152696, -5147589, 614127, -3032151, 6793346], [956435, 855832, 941025, 992833, 911737, 828897, 735521, -261879, 868616, -245071, 683448, 801647, 603879, 441274, -8624332, 479406, 24192, 141404, 214544, 136842, 152871, 134476, 107864, 88068, -162944, 119775, -156766, 69769, 99340, 47233, 42641, -4498644, 55049, 27341], [3021630, -3471013, 4745431, 6304337, 2324137, 1015558, -421375, -2794589, 2684944, 2692606, 1591847, 1702056, -5731487, -6647439, 1241372, -10629150, 5019850, 1217768, -1313640, 1656527, 2191706, 928167, 471960, 120803, -906923, 1043518, 800350, 752413, 712639, -2003933, -2584012, 644637, -5356387, 5638043]]]


def main():
    bonds, ends, links = translation_links()
    print("Verified the periodic tiling and its inter-ring bonds.", flush=True)
    algebra = algebra_on_ring(bonds, ends)
    print("Verified local integer spin operators.", flush=True)
    energy = matching_upper(links, algebra, TAG_SEEDS)
    rounded = -((-energy * 10**9) // 1)
    print(json.dumps({"interval": [str(hourglass_lower()), str(Fraction(rounded, 10**9))]}))


if __name__ == "__main__":
    main()

