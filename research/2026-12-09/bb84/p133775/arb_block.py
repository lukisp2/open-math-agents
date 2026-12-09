"""Rigorous ball evaluation of a polynomial lower square root of one Schur block.

This is a numerical certificate component, conditional on the stated Schur
representation and operator inequalities; no security theorem is claimed here.
"""
import json,math,time,sys
from pathlib import Path
from flint import arb,arb_mat,fmpq,ctx
from krawtchouk import krawtchouk_row

def block(weights,k,prec=2048,steps=60,cap=80,verbose=True,pnum=5351,pden=40000):
 ctx.prec=prec;started=time.time();n=len(weights)-1;m=n-2*k;dim=min(cap,m+1);W=sum(weights);den=pden**n
 mult=math.comb(n,k)-(math.comb(n,k-1) if k else 0)
 cols=[arb(fmpq(weights[k+l],W*math.comb(m,l)*math.comb(n,k+l))) for l in range(m+1)]
 roots=[x.sqrt() for x in cols];X=[];beta=arb(0);tail=arb(0)
 for r in range(m+1):
  rowfac=arb(fmpq(mult*4**k*math.comb(m,r)*(pden-pnum)**(m-r+k)*pnum**(r+k),den))
  K=krawtchouk_row(m,r);diag=rowfac*sum((cols[l]*(v*v) for l,v in enumerate(K)),arb(0));beta+=diag
  if r<dim:
   a=rowfac.sqrt();X.extend(a*v*roots[l] for l,v in enumerate(K))
  else:tail+=diag
 X=arb_mat(dim,m+1,X);R=X*X.transpose()
 scale=arb(2)**math.ceil(math.log2(float(beta.mid())))
 while not beta<scale:scale*=2
 A=R/scale;Y=A;I=arb_mat(dim,dim,[int(i==j) for i in range(dim) for j in range(dim)]);Z=I
 if verbose:print('block',k,'dim',dim,'beta',beta.str(18),'tail',tail.str(8),'setup',time.time()-started,flush=True)
 for it in range(steps):
  T=(3*I-Z*Y)/2;Y,Z=Y*T,T*Z
  if verbose and (it+1)%10==0:
   val=scale*sum(((-1)**(i+j)*Y[i,j]*Y[j,i] for i in range(dim) for j in range(dim)),arb(0))
   print('iteration',it+1,'value',val.str(20),'seconds',time.time()-started,flush=True)
 result=scale*sum(((-1)**(i+j)*Y[i,j]*Y[j,i] for i in range(dim) for j in range(dim)),arb(0))
 err=2*(3*beta*tail).sqrt()
 return result-err,dict(k=k,dimension=dim,precision=prec,steps=steps,affinity_lower_enclosure=(result-err).str(40),compressed=result.str(40),tail_error=err.str(20),elapsed=time.time()-started)
