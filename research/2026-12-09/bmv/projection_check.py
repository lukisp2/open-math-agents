"""Exact finite audits for a restricted BMV coefficient argument.

These tests support, but do not replace, the mathematical proof. They do
not establish the unrestricted refined BMV conjecture.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from collections import Counter
import json
from pathlib import Path

def words(r,s):
    for pos in combinations(range(r+s),r):
        pos=set(pos)
        yield tuple(int(i in pos) for i in range(r+s))

def runs(w):
    return sum(w[i]==1 and w[i-1]==0 for i in range(len(w)))

def average(r,s,c):
    if not r or not s:return F(1)
    return sum((c**runs(w) for w in words(r,s)),F(0))/comb(r+s,r)

def stirling(r,k):
    return sum((-1)**(k-j)*comb(k,j)*j**r for j in range(k+1))//factorial(k)

def occupied(slots,labels):
    return {k:F(factorial(slots)//factorial(slots-k)*stirling(labels,k),slots**labels)
            for k in range(1,min(slots,labels)+1)}

counts=Counter()
for r in range(1,7):
    for s in range(1,7):
        for c in [F(0),F(1,17),F(1,3),F(1,2),F(9,10),F(1)]:
            direct=average(r,s,c)
            formula=sum((F((r+s)*comb(r-1,k-1)*comb(s-1,k-1),k*comb(r+s,r))*c**k for k in range(1,min(r,s)+1)),F(0))
            assert direct==formula
            assert average(r+1,s,c)<=direct and average(r,s+1,c)<=direct
            counts['run_formula_and_monotonicity']+=1
        for letter in (0,1):
            out=Counter()
            for w in words(r,s):
                for gap in range(len(w)+1):
                    v=w[:gap]+(letter,)+w[gap:]
                    assert runs(v)>=runs(w)
                    out[v]+=1
                    counts['individual_insertions']+=1
            assert len(set(out.values()))==1
            assert next(iter(out.values()))==(r+1 if letter else s+1)

# Independent enumeration of labeled slot occupancy and the Stirling formula.
for n in range(1,5):
    for r in range(1,6):
        enum=Counter(len(set(x)) for x in product(range(n),repeat=r))
        assert {k:F(v,n**r) for k,v in enum.items()}==occupied(n,r)
        counts['occupancy_distributions']+=1

# Explicit all binary words and all labeled assignments, versus the reduced
# occupancy formula; every surviving subsequence is read in its original order.
for n,m,r,s in product(range(1,4),repeat=4):
    c=F(2,7);total=F(0);cases=0
    for w in words(n,m):
        ip=[i for i,x in enumerate(w) if x];iq=[i for i,x in enumerate(w) if not x]
        for a in product(range(n),repeat=r):
            for b in product(range(m),repeat=s):
                selected={ip[i] for i in a}|{iq[i] for i in b}
                reduced=tuple(x for i,x in enumerate(w) if i in selected)
                total+=c**runs(reduced);cases+=1
    coeff=total/cases
    reduced=sum((pr*ps*average(R,S,c) for R,pr in occupied(n,r).items() for S,ps in occupied(m,s).items()),F(0))
    assert coeff==reduced and coeff>=average(r,s,c)
    counts['coefficient_couplings']+=1

result=dict(status='all exact checks passed',counts=dict(counts),scope='Finite audits of the rank-one projection coefficient argument; no unrestricted BMV claim')
Path('checks.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
