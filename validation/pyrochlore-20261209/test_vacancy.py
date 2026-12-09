"""Independent exact enumeration; no imports from the proposed certificate."""
from fractions import Fraction as F
from itertools import combinations,product
import json,random
from pathlib import Path
rng=random.Random(92026);checks=0

def ensemble(n,edges,weights,caps):
 out=[]
 for mask in range(1<<len(edges)):
  ds=[0]*n;w=F(1); chosen=set()
  for i,(u,v) in enumerate(edges):
   if mask>>i&1:ds[u]+=1;ds[v]+=1;w*=weights[i];chosen.add(i)
  if all(ds[u]<=caps[u] for u in range(n)):out.append((chosen,ds,w))
 return out

def test(n,edges):
 global checks
 weights=[F(rng.randint(1,5),40) for e in edges]
 inc=[[i for i,e in enumerate(edges) if u in e] for u in range(n)]
 s1=[sum((weights[i] for i in ii),F(0)) for ii in inc]
 s2=[sum((weights[i]*weights[j] for i,j in combinations(ii,2)),F(0)) for ii in inc]
 q=1/(1+max(s2));p=1/(1+max(s1));assert p<=q
 for caps in [[2]*n]+[[rng.randrange(3) for u in range(n)] for _ in range(15)]:
  ens=ensemble(n,edges,weights,caps);z=sum(w for _,_,w in ens)
  for u in range(n):
   z01=sum(w for _,d,w in ens if d[u]<=1);z0=sum(w for _,d,w in ens if d[u]==0)
   assert z01/z>=q;assert z0/z01>=p;checks+=2
 ens=ensemble(n,edges,weights,[2]*n);z=sum(w for _,_,w in ens)
 for u in range(n):
  for i,j in combinations(inc[u],2):
   prob=sum(w for c,d,w in ens if i in c and j in c)/z
   lo=weights[i]*weights[j]*q*q/(1+s1[u]+s2[u]); hi=weights[i]*weights[j]/(1+q*s1[u])
   assert lo<=prob<=hi;checks+=1
 for ei,(u,v) in enumerate(edges):
  base=sum(w for c,d,w in ens if d[u]==d[v]==0)
  iu=[i for i in inc[u] if i!=ei];iv=[i for i in inc[v] if i!=ei]
  for K,J in product([None]+iu,[None]+iv):
   cu=set() if K is None else {K};cv=set() if J is None else {J}
   mass=sum(w for c,d,w in ens if ei not in c and c.intersection(inc[u])==cu and c.intersection(inc[v])==cv)
   whi=(F(1) if K is None else weights[K])*(F(1) if J is None else weights[J])
   wlo=whi*(F(1) if K is None and J is None else q if K is None or J is None else q*p)
   assert wlo<=mass/base<=whi;checks+=1
  a1=sum((weights[i] for i in iu),F(0));b1=sum((weights[i] for i in iv),F(0))
  a2=sum((weights[i]*weights[j] for i,j in combinations(iu,2)),F(0));b2=sum((weights[i]*weights[j] for i,j in combinations(iv,2)),F(0))
  blocked=sum(w for c,d,w in ens if ei not in c and (d[u]==2 or d[v]==2))/base
  assert blocked<=a2*(1+b1+b2)+(1+a1)*b2;checks+=1

graphs=[(3,list(combinations(range(3),2))),(4,list(combinations(range(4),2))),(5,list(combinations(range(5),2))),(6,[(i,j) for i in range(6) for j in range(i+1,6) if i//2!=j//2])]
for n,edges in graphs:
 for rep in range(4):test(n,edges)
out={'passed':True,'exact_inequalities':checks,'graphs':['triangle','K4','K5','octahedron'],'weight_samples_per_graph':4,'arbitrary_capacity_samples_per_graph':16}
print(json.dumps(out));Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
