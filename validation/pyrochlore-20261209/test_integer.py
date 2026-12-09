"""Independent Python-integer cross-checks of the imported limb arithmetic."""
import importlib.util,json
from pathlib import Path
import numpy as np
P=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('certificate',Path(__file__).resolve().parents[2]/'evidence/physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/lukisp2-1/run.py');m=importlib.util.module_from_spec(sp);sp.loader.exec_module(m)
rng=np.random.default_rng(1083);checks=0
for aa,bb,k in [(12,12,17),(14,26,13),(27,19,21),(32,18,19),(39,10,7),(48,4,3),(18,18,4095),(18,18,4096),(18,18,4097)]:
 for repeat in range(8):
  a=rng.integers(-(1<<aa),1<<aa,size=(5,k),dtype=np.int64);b=rng.integers(-(1<<bb),1<<bb,size=(k,6),dtype=np.int64)
  exact=[[sum(int(a[i,l])*int(b[l,j]) for l in range(k)) for j in range(6)] for i in range(5)]
  obj=m.exact_int_matmul_to_obj(a,b)
  assert exact==obj;checks+=30
  if k*int(np.max(abs(a)))*int(np.max(abs(b)))<1<<61:
   assert m.exact_int_matmul_i64(a,b).tolist()==exact;checks+=30
  D=m.exact_int_matmul_to_dmat(a,b,out_bits=30)
  for i in range(5):
   for j in range(6):
    iv=m.dmat_entry_iv(D,i,j);assert iv.a<=exact[i][j]<=iv.b;checks+=1
out={'passed':True,'exact_entry_checks':checks,'bit_scales':[[12,12],[14,26],[27,19],[32,18],[39,10],[48,4]]}
print(json.dumps(out));(P/'b2-fast-integer-arithmetic-test.json').write_text(json.dumps(out,indent=2))
