"""Independent 12-spin wavefunction check of capacity-two local energy decomposition.
Numerical validation at 2e-12 tolerance; not part of the certificate.
"""
import itertools,json
from pathlib import Path
import numpy as np
F=np.complex128
s=np.array([0,1,-1,0],dtype=F)/np.sqrt(2)
t=np.array([[1,0,0,-1],[1j,0,0,1j],[0,1,1,0]],dtype=F)/np.sqrt(2)
vac=np.kron(s,s); one=[np.array([np.kron(x,s) for x in t]),np.array([np.kron(s,x) for x in t])]
pair=np.array([[np.kron(x,y) for y in t] for x in t]); scalar=sum(pair[a,a] for a in range(3))/np.sqrt(3)
# SU(2)-equivariant rotations: vacuum/pair scalar and the two triplet labels.
a,b=3/5,4/5
vac_new=a*vac+b*scalar;scalar_new=-b*vac+a*scalar
for x in range(3):pair[x,x]+=(scalar_new-scalar)/np.sqrt(3)
one=np.array([a*one[0]+b*one[1],-b*one[0]+a*one[1]])
vac=vac_new
local=np.column_stack([vac,*one[0],*one[1],*pair.reshape(9,16)])
assert np.max(abs(local.conj().T@local-np.eye(16)))<2e-15
edges=[(0,1),(0,2),(1,2)];ends={};inc=[]
for u in range(3):
 ii=[i for i,e in enumerate(edges) if u in e];inc.append(ii)
 for k,i in enumerate(ii):ends[u,i]=k
amps=np.array([-.13,-.09,-.17]);weights=amps**2

def state(mask):
 chosen=[i for i in range(3) if mask>>i&1];out=np.zeros(4096,dtype=F)
 for colors in itertools.product(range(3),repeat=len(chosen)):
  cc=dict(zip(chosen,colors));vectors=[]
  for u in range(3):
   active=[i for i in inc[u] if i in cc]
   if len(active)==0:v=vac
   elif len(active)==1:v=one[ends[u,active[0]],cc[active[0]]]
   else:v=pair[cc[inc[u][0]],cc[inc[u][1]]]
   vectors.append(v)
  out+=np.kron(np.kron(vectors[0],vectors[1]),vectors[2])/np.sqrt(3)**len(chosen)
 return out
states=[state(mask) for mask in range(8)]
assert np.max(abs(np.array(states).conj()@np.array(states).T-np.eye(8)))<4e-15

def apply(v,bonds,n=12):
 ix=np.arange(1<<n);out=np.zeros_like(v)
 for i,j,c in bonds:
  unlike=((ix>>i)&1)!=((ix>>j)&1)
  out+=c*np.where(unlike,-.25,.25)*v
  out[unlike]+=c*.5*v[(ix^((1<<i)|(1<<j)))[unlike]]
 return out
# Kronecker order reverses bit-block order. Use full matrices to avoid conventions.
ring_bonds=[(0,1,1.),(2,3,.8),(1,2,.37),(0,3,-.11)]
H4=np.column_stack([apply(np.eye(16,dtype=F)[:,i],ring_bonds,4) for i in range(16)])
Er=float(np.vdot(vac,H4@vac).real)
e1=np.array([sum(np.vdot(v,H4@v).real for v in x)/3-Er for x in one])
e2=sum(np.vdot(v,H4@v).real for v in pair.reshape(9,16))/9-Er
exc=e2-sum(e1)
Hring=[[(4*(2-u)+i,4*(2-u)+j,c) for i,j,c in ring_bonds] for u in range(3)]
link_bonds=[]
for i,(u,v) in enumerate(edges):
 link_bonds.append([(4*(2-u)+(0 if ends[u,i]==0 else 2),4*(2-v)+(0 if ends[v,i]==0 else 2),1.)])
psi=sum(np.prod(amps[[i for i in range(3) if m>>i&1]])*states[m] for m in range(8))
norm=float(np.vdot(psi,psi).real);Z=np.prod(1+weights);assert abs(norm-Z)<2e-15
physical=float(np.vdot(psi,apply(psi,sum(Hring,[])+sum(link_bonds,[]))).real/norm)
formula=3*Er
for u in range(3):
 prob=weights[inc[u][0]]*weights[inc[u][1]]/((1+weights[inc[u][0]])*(1+weights[inc[u][1]]))
 formula+=exc*prob
for i,(u,v) in enumerate(edges):
 edge_num=0
 for m in range(8):
  if m>>i&1:continue
  spectator_weight=np.prod([weights[j] for j in range(3) if m>>j&1])
  n=m|(1<<i)
  V=np.vdot(states[m],apply(states[n],link_bonds[i])).real
  D=np.vdot(states[n],apply(states[n],link_bonds[i])).real
  dE=e1[ends[u,i]]+e1[ends[v,i]]
  edge_num+=spectator_weight*(2*amps[i]*V+weights[i]*(D+dE))
 formula+=edge_num/Z
assert abs(physical-formula)<2e-12,(physical,formula)
out={'passed':True,'spins':12,'subgraphs':8,'norm':norm,'physical_energy':physical,'decomposed_energy':formula,'absolute_error':abs(physical-formula),'pair_excess':float(exc)}
print(json.dumps(out,indent=2));Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
