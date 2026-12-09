"""Independent square-root evaluation from SVD of PSD factors.
Avoids taking square roots of spurious eigenvalues of X @ X.T.
Floating-point only; does not provide certified error bounds.
"""
import numpy as np
from scipy.linalg import svd

def affinity_svd(model,P,Q):
    cb=float(np.sqrt((model.B@P)*(model.B@Q)).sum());ce=0.
    for k,F in model.F:
        X=F*np.sqrt(P[k:k+len(F)]);Y=F*np.sqrt(Q[k:k+len(F)])
        U,x,_=svd(X,full_matrices=False,check_finite=False)
        V,y,_=svd(Y,full_matrices=False,check_finite=False)
        ce+=np.sum(x[:,None]*y[None,:]*(U.T@V)**2)
    return cb,float(ce)
if __name__=='__main__':
    import json,time,sys
    from pathlib import Path
    from exchangeable import Model
    rows=[]
    for name in sys.argv[1:]:
        r=json.loads(Path(name).read_text());m=Model(r['n'],r['p']);P=np.array(r['P'])
        cb,ce=affinity_svd(m,P,P[::-1]);row=dict(file=name,n=r['n'],p=r['p'],CB=cb,CE_svd=ce,CE_eigh=r['CE'],log_ratio_svd=np.log(ce/cb),log_ratio_eigh=r['log_ratio']);print(json.dumps(row),flush=True);rows.append(row)
    Path('svd-audit.json').write_text(json.dumps(rows,indent=2))
