"""Exploratory finite BB84 affinity metrics; floating point, NOT a certificate.

Channel and affinity criterion: DTitovAI, Physics Commons issue 231, proof.md
at 1b6ca2bf8e7dacfbef4d582bc74be350a97ad83b. The finite Schur decomposition
and arbitrary exchangeable/tangent search below are independently implemented.
"""
import math
import numpy as np
from scipy.linalg import eigh
from scipy.special import comb
from scipy.stats import binom

def krawtchouk_row(m,r):
    row=[1]
    if m:row.append(m-2*r)
    for l in range(1,m):
        num=(m-2*r)*row[-1]-(m-l+1)*row[-2]
        assert num%(l+1)==0
        row.append(num//(l+1))
    return row

class FastModel:
    def __init__(self,n,p):
        self.n,self.p=n,p
        self.c=1-2*p
        self.B=np.array([np.convolve(binom.pmf(np.arange(k+1),k,1-p),
              binom.pmf(np.arange(n-k+1),n-k,p)) for k in range(n+1)]).T
        self.F=[]
        for k in range(n//2+1):
            m=n-2*k
            mult=math.comb(n,k)-(math.comb(n,k-1) if k else 0)
            F=np.zeros((m+1,m+1))
            choose=np.array([math.comb(m,r) for r in range(m+1)],dtype=float)
            roots=np.sqrt(choose)
            for r in range(m+1):
                K=np.array(krawtchouk_row(m,r),dtype=float)
                F[r,:]=((1-p)**((m-r)/2)*p**(r/2)*roots[r])*K/roots
            F *= (2*math.sqrt(p*(1-p)))**k*math.sqrt(mult)
            F /= np.sqrt(np.array([math.comb(n,k+l) for l in range(m+1)],dtype=float))[None,:]
            self.F.append((k,F))
        self.odd=np.zeros((n+1,(n+1)//2))
        for k in range((n+1)//2):self.odd[k,k]=1;self.odd[n-k,k]=-1

    def blocks(self,P):
        return [F@(P[k:k+len(F),None]*F.T) for k,F in self.F]

    def matrices(self,P,V=None,cutoff=1e-14):
        P=np.asarray(P,dtype=float)
        assert min(P)>0 and abs(P.sum()-1)<1e-10
        if V is None:V=P[:,None]*self.odd
        BP=self.B@P;BV=self.B@V
        KB=.5*BV.T@(BV/BP[:,None])
        KE=np.zeros_like(KB);trace=0.;negative=0.
        for k,F in self.F:
            rho=F@(P[k:k+len(F),None]*F.T)
            lam,U=eigh((rho+rho.T)/2,check_finite=False)
            trace+=lam.sum();negative=min(negative,lam[0])
            assert lam[0]>=-1e-12*max(lam[-1],1e-300)
            roots=np.sqrt(np.maximum(lam,cutoff*max(lam[-1],1e-300)))
            Z=U.T@F
            D=np.einsum('il,jl,la->aij',Z,Z,V[k:k+len(F)],optimize=True)
            D /= (roots[:,None]+roots[None,:])[None,:,:]
            D=D.reshape(len(KE),-1)
            KE+=2*D@D.T
        assert abs(trace-1)<1e-9,(trace,self.n,self.p)
        return KB,(KE+KE.T)/2,V

    def optimum(self,P,cutoff=1e-14,ranktol=1e-12):
        KB,KE,V=self.matrices(P,cutoff=cutoff)
        ev,U=eigh(KE,check_finite=False)
        keep=ev>ranktol*ev[-1]
        W=U[:,keep]/np.sqrt(ev[keep])[None,:]
        val,vec=eigh(W.T@KB@W,check_finite=False)
        tangent=V@W@vec[:,-1]
        tangent/=np.max(np.abs(tangent/P))
        return float(val[-1]),tangent,int(keep.sum())

    def affinity(self,P,Q):
        cb=float(np.sqrt((self.B@P)*(self.B@Q)).sum());ce=0.
        for R,S in zip(self.blocks(P),self.blocks(Q)):
            x,U=eigh(R);y,W=eigh(S)
            ce+=np.sum(np.sqrt(np.maximum(x,0))[:,None]*np.sqrt(np.maximum(y,0))[None,:]*(U.T@W)**2)
        return cb,float(ce)

def symmetric_profile(n,z):
    z=np.asarray(z);v=np.r_[z,z[-(2-n%2)::-1]]
    assert len(v)==n+1
    v=np.exp(v-np.max(v));return v/v.sum()

def beta_binomial(n,concentration):
    from scipy.special import betaln,gammaln
    k=np.arange(n+1);a=concentration
    z=gammaln(n+1)-gammaln(k+1)-gammaln(n-k+1)+betaln(k+a,n-k+a)-betaln(a,a)
    z=np.exp(z-z.max());return z/z.sum()
