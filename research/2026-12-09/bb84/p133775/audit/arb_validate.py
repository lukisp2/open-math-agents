import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import json,math,numpy as np
from pathlib import Path
from scipy.linalg import eigh
from flint import arb,ctx
from arb_block import block
from fast_model import FastModel
from svd_affinity import affinity_svd
rows=[]
for n in [1,2,3,4,6,7]:
 weights=[(i+1)**2+3 for i in range(n+1)];P=np.array(weights,dtype=float);P/=P.sum();Q=P[::-1];p=5351/40000
 ce=sum((block(weights,k,prec=2048,steps=60,cap=80,verbose=False)[0] for k in range(n//2+1)),arb(0))
 m=FastModel(n,p);cb,sv=affinity_svd(m,P,Q)
 A=np.array([[math.sqrt(1-p),math.sqrt(1-p)],[math.sqrt(p),-math.sqrt(p)]]);F=A
 for _ in range(n-1):F=np.kron(F,A)
 w=np.array([i.bit_count() for i in range(2**n)]);C=np.array([math.comb(n,int(i)) for i in w]);R=F@np.diag(P[w]/C)@F.T;S=F@np.diag(Q[w]/C)@F.T
 a,U=eigh(R);b,V=eigh(S);dense=np.sum(np.sqrt(np.maximum(a,0))[:,None]*np.sqrt(np.maximum(b,0))[None,:]*(U.T@V)**2)
 assert abs(float(ce.mid())-sv)<2e-12 and abs(sv-dense)<2e-12
 row=dict(n=n,polynomial_lower_enclosure=ce.str(35),schur_svd=sv,direct_tensor=float(dense));rows.append(row);print(row,flush=True)
Path('arb-validation.json').write_text(json.dumps(rows,indent=2))
