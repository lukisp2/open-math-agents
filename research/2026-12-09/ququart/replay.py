"""Independent standard-library replay of saved integer pairing witnesses."""
import json,itertools,math
from fractions import Fraction as F
from pathlib import Path

data=json.loads(Path('search-result.json').read_text());rays=data['rays']
def determinant(vectors):
    # Fraction Gaussian elimination is independent of the search's vectorized
    # signed permutation expansion.
    a=[[F(x) for x in v] for v in vectors];result=F(1)
    for k in range(4):
        pivot=next((i for i in range(k,4) if a[i][k]),None)
        if pivot is None:return F(0)
        if pivot!=k:a[k],a[pivot]=a[pivot],a[k];result=-result
        v=a[k][k];result*=v
        for i in range(k+1,4):
            factor=a[i][k]/v
            for j in range(k,4):a[i][j]-=factor*a[k][j]
    return result

for frame in data['frames']:
    supp=frame['support'];weights=list(map(F,frame['weights']))
    assert len(supp)==len(set(supp)) and all(w>0 for w in weights)
    for i,j in itertools.product(range(4),repeat=2):
        assert sum((w*rays[k][i]*rays[k][j] for k,w in zip(supp,weights)),F(0))==int(i==j)
checked=0;cache={}
for item in data['pairing_certificates']:
    ia,ib=item['frames'];E=item['first'];G=item['second']
    assert set(E)<=set(data['frames'][ia]['support'])
    assert set(G)<=set(data['frames'][ib]['support'])
    for mask in range(16):
        selected=tuple(sorted(G[i] if mask>>i&1 else E[i] for i in range(4)))
        if selected not in cache:cache[selected]=determinant([rays[j] for j in selected])
        assert cache[selected]!=0
        checked+=1
result=dict(status='all exact checks passed',frames=len(data['frames']),pairings=len(data['pairing_certificates']),transversals=checked,distinct_determinants=len(cache),method='Fraction Gaussian elimination and full rational covariance identity')
Path('replay-result.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
