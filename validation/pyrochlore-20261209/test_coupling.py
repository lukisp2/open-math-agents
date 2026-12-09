"""Independent exact-symbolic audit of all retained and omitted SU(2) couplings."""
import os
for k in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):os.environ[k]='1'
import importlib.util,itertools,json
from pathlib import Path
import sympy as s
from sympy.physics.wigner import clebsch_gordan as cg
P=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('certificate',Path(__file__).resolve().parents[2]/'evidence/physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/lukisp2-1/run.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
actualH,actualT=m.build_exact_cg_iv();cgmat={};Tc={};retained=omitted=0
for a,b in itertools.product(range(3),repeat=2):
 for J in range(abs(a-b),min(2,a+b)+1):
  cgmat[a,b,J]=s.Matrix([[cg(a,b,J,ma,mb,M) for M in range(J,-J-1,-1)] for ma in range(a,-a-1,-1) for mb in range(b,-b-1,-1)])
for so,si in itertools.product(range(3),repeat=2):
 if abs(so-si)>1 or so==si==0:continue
 C=cgmat[si,1,so]
 z=s.Matrix(2*so+1,2*si+1,lambda o,i:C[i*3+1,o]);p=s.Matrix(2*so+1,2*si+1,lambda o,i:-s.sqrt(2)*C[i*3,o]);n=s.Matrix(2*so+1,2*si+1,lambda o,i:s.sqrt(2)*C[i*3+2,o]);sc=z[0,0] if so==si else p[0,0] if so>si else n[0,0]
 Tc[so,si]=tuple(x/sc for x in (z,p,n))

def check(value,key,table):
 global retained,omitted
 value=s.simplify(value)
 if key not in table:
  assert value==0,(key,value);omitted+=1
 else:
  retained+=1
  # 80-digit independent evaluation; interval widths are about 1e-29.
  expected=m.mpmath.mpf(str(value.evalf(80)))
  assert table[key].a<=expected<=table[key].b,(key,value,str(table[key]))
for J in range(3):
 blocks=[(a,b) for a,b in itertools.product(range(3),repeat=2) if abs(a-b)<=J<=a+b]
 for (a1,b1),(a0,b0) in itertools.product(blocks,repeat=2):
  if (a1,a0) not in Tc or (b1,b0) not in Tc:continue
  az,ap,an=Tc[a1,a0];bz,bp,bn=Tc[b1,b0]
  O=s.kronecker_product(az,bz)+(s.kronecker_product(ap,bn)+s.kronecker_product(an,bp))/2
  val=(cgmat[a1,b1,J][:,0].T*O*cgmat[a0,b0,J][:,0])[0]
  check(val,(J,a1,b1,a0,b0),actualH)
for side in range(2):
 for so,si in [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)]:
  bo=[(a,b) for a,b in itertools.product(range(3),repeat=2) if abs(a-b)<=so<=a+b]
  bi=[(a,b) for a,b in itertools.product(range(3),repeat=2) if abs(a-b)<=si<=a+b]
  for (a1,b1),(a0,b0) in itertools.product(bo,bi):
   if side==0:
    if b1!=b0 or (a1,a0) not in Tc:continue
    t=Tc[a1,a0][0 if so==si else 1 if so>si else 2];O=s.kronecker_product(t,s.eye(2*b0+1))
   else:
    if a1!=a0 or (b1,b0) not in Tc:continue
    t=Tc[b1,b0][0 if so==si else 1 if so>si else 2];O=s.kronecker_product(s.eye(2*a0+1),t)
   val=(cgmat[a1,b1,so][:,0].T*O*cgmat[a0,b0,si][:,0])[0]
   check(val,(side,so,si,a1,b1,a0,b0),actualT)
out={'passed':True,'retained_interval_coefficients':retained,'omitted_coefficients_proved_exactly_zero':omitted}
print(json.dumps(out));(P/'b2-coupling-test.json').write_text(json.dumps(out,indent=2))
