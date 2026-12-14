import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import lcm, log2, comb
from itertools import combinations_with_replacement, permutations
# ---- (1) polarized.tex: integer mass of the signed table after clearing denominators ----
def lagrange_coeff_weights(nodes, k):
    # weights w_m with sum_m w_m f(nodes[m]) = [x^k] f for all f of degree < len(nodes)
    n=len(nodes); W=[]
    for m in range(n):
        # coefficients of prod_{i!=m}(x-nodes[i])/(nodes[m]-nodes[i])
        poly=[Fr(1)]
        den=Fr(1)
        for i in range(n):
            if i==m: continue
            poly=[Fr(0)]+poly
            for t in range(len(poly)-1): poly[t]-=nodes[i]*poly[t+1]
            den*=(nodes[m]-nodes[i])
        W.append(poly[k]/den)
    return W
wu=lagrange_coeff_weights(list(range(5)),4)
wv=lagrange_coeff_weights(list(range(25)),7)
rows=[Fr(19,4),Fr(-13,4),Fr(34,4)]
allw=[r*a*b for r in rows for a in wu for b in wv]
L=1
for w in allw: L=lcm(L,w.denominator)
mass=sum(abs(w)*L for w in allw)
print(f"(1) signed table: {sum(1 for w in allw if w!=0)} nonzero (row,u,v) entries; common denominator ~2^{log2(L):.1f}; integer |mass| ~ 2^{log2(mass):.1f}")
print(f"    => E = F_2^e needs |E| >= mass, i.e. e >= {int(log2(mass))+1}; |H| = 2^(e+n) with n 'sufficiently large' (polarized.tex Lemma 8.1)")
# ---- (2) gaps.tex Lemma 3.1 (Lemma T) for m=4, E=12 (A=3): existence of symmetric T ----
def partitions_exact(n,k,minpart=1):
    if k==0: 
        if n==0: yield ()
        return
    for first in range(minpart, n//k+1):
        for rest in partitions_exact(n-first,k-1,first): yield (first,)+rest
def lemmaT(m,E):
    parts=list(partitions_exact(E,m))  # exponents all >=1 (divisible by Z1...Zm)
    # T = sum_lambda c_lambda m_lambda ; evaluate T_j(y,z): coefficient of y^a z^(E-a) in m_lambda(y,..,y,z,..,z)
    def mlam_jcoeffs(lam,j):
        # sum over distinct permutations of lam assigned to positions; first j positions get y
        res={}
        for perm in set(permutations(lam)):
            a=sum(perm[:j]); res[a]=res.get(a,0)+1
        return res
    unknowns=len(parts); eqs=[]; rhs=[]
    # diagonal: T(y,..,y)=y^E  -> sum_lambda c_lambda * (#distinct perms) = 1
    eqs.append([Fr(len(set(permutations(l)))) for l in parts]); rhs.append(Fr(1))
    # affine in j for 1<=j<=m-1: second differences T_{j-1}-2T_j+T_{j+1}=0 for j=2..m-2, coefficientwise in y^a
    for j in range(2,m-1):
        for a in range(E+1):
            row=[]
            for l in parts:
                c=[mlam_jcoeffs(l,jj).get(a,0) for jj in (j-1,j,j+1)]
                row.append(Fr(c[0]-2*c[1]+c[2]))
            if any(row): eqs.append(row); rhs.append(Fr(0))
    # gaussian elimination: consistency check
    M=[r[:]+[b] for r,b in zip(eqs,rhs)]; n=unknowns; piv=0
    for col in range(n):
        p=next((i for i in range(piv,len(M)) if M[i][col]!=0),None)
        if p is None: continue
        M[piv],M[p]=M[p],M[piv]
        for i in range(len(M)):
            if i!=piv and M[i][col]!=0:
                f=M[i][col]/M[piv][col]; M[i]=[x-f*y for x,y in zip(M[i],M[piv])]
        piv+=1
    consistent=all(any(x!=0 for x in r[:-1]) or r[-1]==0 for r in M)
    return consistent, unknowns, len(eqs)
for (m,E) in [(4,12),(5,15),(4,13)]:
    ok,u,e=lemmaT(m,E)
    print(f"(2) gaps Lemma T  m={m} E={E}: symmetric T with diagonal y^E and T_j affine in j exists: {ok}  ({u} unknowns, {e} equations)")
