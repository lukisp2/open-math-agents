"""Exact-symbolic check of spectator-traced spin-one pair coefficients."""
import sympy as s,json
from sympy.physics.wigner import clebsch_gordan as cg
from pathlib import Path

def canon(so,si,component='z'):
 z=s.Matrix(2*so+1,2*si+1,lambda o,i:cg(si,1,so,si-i,0,so-o))
 p=s.Matrix(2*so+1,2*si+1,lambda o,i:-s.sqrt(2)*cg(si,1,so,si-i,1,so-o))
 n=s.Matrix(2*so+1,2*si+1,lambda o,i:s.sqrt(2)*cg(si,1,so,si-i,-1,so-o))
 sc=z[0,0] if so==si else p[0,0] if so>si else n[0,0]
 return {'z':z,'p':p,'n':n}[component]/sc
# beta for ordered (active,spectator). Reverse 0<-1 reduced element equals
# transpose of forward T+ at highest weights (the stored T_10 parameter).
beta=[]
for J in range(3):
 T=canon(J,1)
 value=0
 for nu in range(-1,2):
  if abs(nu)<=J:value+=cg(1,1,J,0,nu,nu)*T[J-nu,1-nu]/3
 beta.append(s.simplify(value))
expected=[s.sqrt(s.Rational(3,2))/9,-s.sqrt(2)/3,-5/(9*s.sqrt(2))]
assert all(s.simplify(a-b)==0 for a,b in zip(beta,expected)),(beta,expected)
# gamma is the effective spin-one Tz matrix element at active m=+1,
# after tracing the spectator. The 0<->1 and 1<->2 blocks both contribute.
coeff={}
for so,si in [(1,1),(2,2),(1,0),(0,1),(2,1),(1,2)]:
 T=canon(so,si);value=0
 for nu in range(-1,2):
  M=1+nu
  if abs(M)<=so and abs(M)<=si:
   value+=cg(1,1,so,1,nu,M)*cg(1,1,si,1,nu,M)*T[so-M,si-M]/3
 coeff[so,si]=s.simplify(value)
assert coeff[1,1]==s.Rational(1,6)
assert coeff[2,2]==s.Rational(5,12)
assert s.simplify(coeff[1,0]+coeff[0,1]+1/(3*s.sqrt(3)))==0
assert s.simplify(coeff[2,1]+coeff[1,2]+s.Rational(5,18))==0
out={'passed':True,'beta':[str(x) for x in beta],'gamma':{str(k):str(v) for k,v in coeff.items()}}
print(json.dumps(out,indent=2));Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2))
