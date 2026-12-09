"""Exact validation after exploratory LP sampling of real tight frames.

No numerical zero is accepted as a linear-dependence certificate. Every
published pairing has all 16 determinants checked in integer arithmetic.
Sampling is not exhaustive over frames or all four-dimensional POVMs.
"""
import itertools as it,json,time,math,sys,hashlib
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog

started=time.time();rng=np.random.default_rng(20261209)
rays=[v for v in it.product([-1,0,1],repeat=4) if any(v) and next(x for x in v if x)!=-1]
assert len(rays)==40
upper=list(it.combinations_with_replacement(range(4),2))
A=np.array([[v[i]*v[j] for v in rays] for i,j in upper],dtype=int)
b=np.array([int(i==j) for i,j in upper],dtype=int)

def parity(p):return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
perms=list(it.permutations(range(4)))
quads=list(it.combinations(range(40),4));M=np.array([[rays[j] for j in q] for q in quads],dtype=np.int64)
dets=np.zeros(len(quads),dtype=np.int64)
for p in perms:dets+=parity(p)*np.prod(M[:,range(4),p],axis=1)
# Entries have magnitude <=1; each of the 24 products is integral with
# magnitude <=1, so signed int64 arithmetic is exact without overflow.
det={q:int(d) for q,d in zip(quads,dets)}
def independent(v):return len(set(v))==4 and det[tuple(sorted(v))]!=0

frames={};rejected=0
for i in range(6000):
    c=rng.normal(size=40)
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,None),method='highs')
    assert sol.success
    support=tuple(np.flatnonzero(sol.x>1e-8).tolist())
    if support not in frames:
        w=[Fraction(float(sol.x[j])).limit_denominator(100000) for j in support]
        if not(all(x>0 for x in w) and all(sum((int(A[k,j])*x for j,x in zip(support,w)),Fraction(0))==int(b[k]) for k in range(10))):
            rejected+=1;continue
        frames[support]=w
    if i%1000==0:print('LP',i,'unique exact frames',len(frames),'seconds',time.time()-started,flush=True)
supports=list(frames);rng.shuffle(supports)
bases={s:[q for q in it.combinations(s,4) if independent(q)] for s in supports}

def pairing(E,F):
    for perm in perms:
        G=tuple(F[j] for j in perm)
        if all(independent(tuple(G[i] if mask>>i&1 else E[i] for i in range(4))) for mask in range(1,15)):
            return G
    return None

records=[];hard=[];tested=0;shared=0
all_pairs="--all" in sys.argv;digest=hashlib.sha256()
for ia,sa in enumerate(supports):
    for ib in range(ia+1,len(supports)):
        sb=supports[ib]
        if set(sa)&set(sb):shared+=1;continue
        found=None
        for E in bases[sa]:
            for F in bases[sb]:
                G=pairing(E,F)
                if G is not None:found=(E,G);break
            if found:break
        tested+=1
        if found:
            E,G=found
            assert all(independent(tuple(G[i] if mask>>i&1 else E[i] for i in range(4))) for mask in range(16))
            record=dict(frames=[ia,ib],first=E,second=G)
            digest.update((json.dumps(record,separators=(",",":"))+"\n").encode())
            if not all_pairs:records.append(record)
        else:
            hard.append([ia,ib]);print('OBSTRUCTION',sa,sb,flush=True)
        if tested%1000==0:print('pairs',tested,'obstructions',len(hard),'seconds',time.time()-started,flush=True)
        if tested>=10000 and not all_pairs:break
    if tested>=10000 and not all_pairs:break
result=dict(seed=20261209,lp_trials=6000,exact_frames=len(frames),reconstruction_rejections=rejected,tested_disjoint_pairs=tested,skipped_shared_ray_pairs=shared,obstructions=hard,elapsed=time.time()-started,all_sampled_frame_pairs=all_pairs,pairing_digest=digest.hexdigest(),rays=rays,frames=[dict(support=s,weights=[str(x) for x in frames[s]]) for s in supports],pairing_certificates=records,scope='Sampled real ternary-ray frames only; not exhaustive and not a general impossibility proof')
Path('all-pairs-result.json' if all_pairs else 'search-result.json').write_text(json.dumps(result,indent=2));print({k:v for k,v in result.items() if k not in ['rays','frames','pairing_certificates']},flush=True)
