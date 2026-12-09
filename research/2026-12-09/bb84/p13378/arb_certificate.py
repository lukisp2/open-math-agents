"""Finite Schur-matrix affinity certificate, not a threshold optimality proof.

Input distribution is given by exact integer weights. All numerical bounds
are ball arithmetic; each block uses a polynomial lower matrix square root.
See the accompanying derivation for the physical reduction and tail bound.
"""
import json,time,hashlib
from pathlib import Path
from flint import arb,fmpq,fmpz_poly,ctx
from arb_block import block
ctx.prec=2048;started=time.time()
data=json.loads(Path('arb-weights.json').read_text());weights=data['weights'];n=data['n'];W=sum(weights)
assert n==256 and data['p_numerator']==6689 and data['p_denominator']==50000
assert len(weights)==n+1 and min(weights)>0 and W>0
# Exact Bob BSC polynomial with p=6689/50000.
a=fmpz_poly([6689,43311]);b=fmpz_poly([43311,6689]);ap=[fmpz_poly([1])];bp=[fmpz_poly([1])]
for _ in range(n):ap.append(ap[-1]*a);bp.append(bp[-1]*b)
y=fmpz_poly([0])
for k,w in enumerate(weights):y+=w*ap[k]*bp[n-k]
den=W*50000**n
assert sum(int(y[j]) for j in range(n+1))==den
CB=sum((arb(fmpq(y[j]*y[n-j],den*den)).sqrt() for j in range(n+1)),arb(0))
print('CB',CB.str(50),'seconds',time.time()-started,flush=True)
CE=arb(0);rows=[]
for k in range(81):
 lower,row=block(weights,k,prec=2048,steps=60,cap=80,verbose=False)
 assert lower.is_finite(),(k,row)
 # Affinities of positive semidefinite blocks are nonnegative.
 if lower>0:CE+=lower
 else:
  assert abs(float(lower.mid()))<1e-10,(k,row)
  row['omitted_nonpositive_bound']=True
 rows.append(row)
 print('sector',k,'lower',lower.str(16),'partial',CE.str(20),'elapsed',time.time()-started,flush=True)
 Path('arb-certificate-progress.json').write_text(json.dumps(dict(completed_sector=k,CB=CB.str(60),CE_lower=CE.str(60),elapsed=time.time()-started,blocks=rows),indent=2))
delta=CE-CB
result=dict(n=n,p='6689/50000',precision_bits=2048,polynomial_steps=60,row_cap=80,sectors=list(range(81)),weights_sha256=hashlib.sha256(Path('arb-weights.json').read_bytes()).hexdigest(),CB_enclosure=CB.str(60),CE_lower_enclosure=CE.str(60),advantage_lower_enclosure=delta.str(60),strict_positive=bool(delta>0),elapsed=time.time()-started,blocks=rows)
Path('arb-certificate-result.json').write_text(json.dumps(result,indent=2));print('RESULT',delta.str(50),'strict_positive',bool(delta>0),'seconds',time.time()-started,flush=True)
assert delta>0,'The attempted certificate did not establish a positive gap.'
