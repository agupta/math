# Minimal exact multivariate polynomial arithmetic over Q (dict: exponent tuple -> Fraction)
from fractions import Fraction as Fr
from itertools import product
class P:
    def __init__(s, n, d=None): s.n=n; s.d={k:v for k,v in (d or {}).items() if v!=0}
    @staticmethod
    def const(n,c): return P(n,{(0,)*n:Fr(c)})
    @staticmethod
    def var(n,i): e=[0]*n; e[i]=1; return P(n,{tuple(e):Fr(1)})
    def __add__(s,o):
        o=o if isinstance(o,P) else P.const(s.n,o); d=dict(s.d)
        for k,v in o.d.items(): d[k]=d.get(k,0)+v
        return P(s.n,d)
    __radd__=__add__
    def __neg__(s): return P(s.n,{k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-(o if isinstance(o,P) else P.const(s.n,o)))
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,P): return P(s.n,{k:v*Fr(o) for k,v in s.d.items()})
        d={}
        for k1,v1 in s.d.items():
            for k2,v2 in o.d.items():
                k=tuple(a+b for a,b in zip(k1,k2)); d[k]=d.get(k,0)+v1*v2
        return P(s.n,d)
    __rmul__=__mul__
    def __pow__(s,e):
        r=P.const(s.n,1)
        for _ in range(e): r=r*s
        return r
    def iszero(s): return not s.d
    def coeff(s,k): return s.d.get(tuple(k),Fr(0))
    def subst(s, imgs, m):
        # substitute variable i -> imgs[i] (polys in m vars)
        r=P(m,{})
        for k,v in s.d.items():
            t=P.const(m,v)
            for i,e in enumerate(k):
                if e: t=t*(imgs[i]**e)
            r=r+t
        return r
    def homog(s,deg,idx=None):
        idx=idx if idx is not None else range(s.n)
        return P(s.n,{k:v for k,v in s.d.items() if sum(k[i] for i in idx)==deg})
    def __repr__(s): return repr(sorted(s.d.items()))
