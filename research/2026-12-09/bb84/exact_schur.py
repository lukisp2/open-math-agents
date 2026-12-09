"""Exact rational Schur audit, independent of production Krawtchouk code.
Diagonally similar rational matrices remove square-root row factors.
Sector multiplicity is kept OUTSIDE each physical block.
"""
from flint import fmpq as Q, fmpq_mat as Mat, fmpq_poly as Poly
from math import comb
from itertools import product
from pathlib import Path
import hashlib,json,time

def trace(A): return sum((A[i,i] for i in range(A.nrows())),Q(0))
def K(m,r,l):
 return sum((-1)**j*comb(r,j)*comb(m-r,l-j) for j in range(max(0,l-(m-r)),min(r,l)+1))
def reverse(A,parity):
 return Mat(A.nrows(),A.nrows(),[(-1)**(parity[i]+parity[j])*A[i,j] for i in range(A.nrows()) for j in range(A.nrows())])
def full(n,u,v,w):
 W=sum(w);N=2**n;p=Q(u,v);q=1-p;bits=[i.bit_count() for i in range(N)]
 coeff=[Q(w[k],W*comb(n,k)) for k in bits]
 kernel=[sum(((-1)**((t&z).bit_count())*coeff[z] for z in range(N)),Q(0)) for t in range(N)]
 d=[q**(n-k)*p**k for k in bits]
 R=Mat(N,N,[kernel[i^j]*d[j] for i in range(N) for j in range(N)])
 return R,reverse(R,bits)
def blocks(n,u,v,w):
 W=sum(w);p=Q(u,v);q=1-p;out=[]
 for k in range(n//2+1):
  m=n-2*k;g=comb(n,k)-(comb(n,k-1) if k else 0)
  values=[[K(m,r,l) for l in range(m+1)] for r in range(m+1)]
  coeff=[Q(w[k+l],W*comb(m,l)*comb(n,k+l)) for l in range(m+1)]
  d=[4**k*comb(m,r)*q**(m-r+k)*p**(r+k) for r in range(m+1)]
  R=Mat(m+1,m+1,[sum((values[r][l]*values[s][l]*coeff[l] for l in range(m+1)),Q(0))*d[s] for r in range(m+1) for s in range(m+1)])
  out.append((g,R,reverse(R,list(range(m+1)))))
 return out

def mixed_traces(R,S,depth=4):
 result={}
 def walk(prefix,A):
  result[prefix]=trace(A)
  if len(prefix)<depth:
   walk(prefix+'R',A*R);walk(prefix+'S',A*S)
 walk('R',R);walk('S',S)
 return result

def main():
 started=time.time();rows=[]
 for n,(u,v),law in product(range(1,7),[(1,7),(107,800),(5351,40000)],range(2)):
  w=[(i+1)**2+3 if law==0 else (7*i*i+11*i+5)%23+1 for i in range(n+1)]
  R,S=full(n,u,v,w);bs=blocks(n,u,v,w)
  assert trace(R)==1 and trace(S)==1
  assert sum(g*A.nrows() for g,A,B in bs)==2**n
  charchecks=[]
  for t in [0,1,2]:
   actual=(R+t*S).charpoly();expected=Poly([1])
   for g,A,B in bs:expected*=((A+t*B).charpoly())**g
   assert actual==expected,(n,u,v,law,t,'characteristic polynomial')
   charchecks.append(hashlib.sha256(str(actual).encode()).hexdigest())
  actual=mixed_traces(R,S);expected={word:Q(0) for word in actual}
  for g,A,B in bs:
   for word,value in mixed_traces(A,B).items():expected[word]+=g*value
  assert actual==expected,(n,u,v,law,'mixed traces')
  digest=hashlib.sha256(json.dumps({w:str(actual[w]) for w in sorted(actual)},sort_keys=True).encode()).hexdigest()
  row=dict(n=n,p=f'{u}/{v}',weight_law=law,charpoly_checks=3,mixed_trace_checks=len(actual),charpoly_sha256=charchecks,mixed_trace_sha256=digest,elapsed=time.time()-started)
  rows.append(row);print(json.dumps(row),flush=True)
 result=dict(status='all exact checks passed',rows=rows,charpoly_checks=sum(r['charpoly_checks'] for r in rows),mixed_trace_checks=sum(r['mixed_trace_checks'] for r in rows),elapsed=time.time()-started,scope='n=1..6, three rational error rates, two positive integer weight laws; finite audit, not a proof for arbitrary n')
 Path('exact-schur-result.json').write_text(json.dumps(result,indent=2));print(json.dumps({k:v for k,v in result.items() if k!='rows'}),flush=True)
if __name__=='__main__':main()
