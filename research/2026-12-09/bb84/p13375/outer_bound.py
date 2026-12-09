"""Check a finite outer length using conservative certified rational inputs."""
import json,hashlib
from pathlib import Path
from flint import arb,ctx
ctx.prec=256
r=json.loads(Path('arb-certificate-result.json').read_text())
assert r['strict_positive']
assert hashlib.sha256(Path('arb-weights.json').read_bytes()).hexdigest()==r['weights_sha256']
ce=arb('0.9232197009157349');cb=arb('0.9232197003707485')
assert arb(r['CE_lower_enclosure'])>ce
assert arb(r['CB_enclosure'])<cb
assert 0<cb<ce<1
rows=[]
for j in range(20,51):
 N=2**j
 lhs=N*(ce/cb).log()
 rhs=(32*arb(1).exp()/9).log()+(1+4*(N*(1/ce-1)).sqrt()).log()+(1+arb(2).log()-N*cb.log()).log()
 gap=lhs-rhs
 row=dict(N=N,raw_bits=256*N,log_comparison_margin=gap.str(40),positive=bool(gap>0))
 rows.append(row)
 if gap>0:break
assert rows[-1]['positive']
result=dict(CB_upper='0.9232197003707485',CE_lower='0.9232197009157349',tested_powers_of_two=rows,chosen=rows[-1],conditional_on='Finite outer entropy inequality in DTitovAI PC231 pinned proof, not an independent full-security validation')
Path('outer-bound-result.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
