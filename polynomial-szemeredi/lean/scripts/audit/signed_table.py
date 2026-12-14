import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poly import P, Fr
# --- polarized.tex Section 8, "A signed table" (lines 1120-1165) ---
# variables: 0:Y 1:Y'
n=2
Y,Yp=P.var(n,0),P.var(n,1)
def q0(b,c,d,var):
    e0=-2*b*d-c*c-b*b*c; f=-b*e0-c*d
    coeffs=[0,1,b,c,d,e0,f]
    return sum((Fr(coeffs[k])*var**k for k in range(1,7)), P.const(n,0)), coeffs
rows=[((0,0,1),Fr(19,4)),((1,1,0),Fr(-13,4)),((1,0,0),Fr(34,4))]
B=lambda u,v: u**3*v - 2*u**2*v**2 + u*v**3
ok=True
# (eq:low): [Y^7] q^j = 0, j=1..3, on each row (also symbolic check below)
for (bcd,w) in rows:
    q,_=q0(*bcd,Y)
    for j in (1,2,3):
        c=(q**j).coeff((7,0))
        print(f"row {bcd}: [Y^7]q^{j} = {c}"); ok &= (c==0)
# (eq:contrast) second half: L([Y^7] q^4) = sum_rows w * [Y^7]q_row^4
tot=Fr(0)
for (bcd,w) in rows:
    q,_=q0(*bcd,Y); c=(q**4).coeff((7,0)); print(f"row {bcd}: [Y^7]q^4 = {c}, weight {w}"); tot+=w*c
print("L([Y^7]q^4) =",tot); ok &= (tot!=0)
# (eq:contrast) first half: L(B(q(Y),q(Y'))) = sum_rows w * (total-degree-7 part of B(q(Y),q(Y')))
acc=P(n,{})
for (bcd,w) in rows:
    q,_=q0(*bcd,Y); qp,_=q0(*bcd,Yp)
    acc=acc+ w*B(q,qp).homog(7)
print("L(B(q(Y),q(Y'))) total-degree-7 part is zero:", acc.iszero(), acc)
ok &= acc.iszero()
# Partition table check (lines 1153-1159): weights of partitions 1114,1123,1222 are signed means of 4d,12bc,4b^3
pw={'1114':sum(w*4*bcd[2] for bcd,w in rows),'1123':sum(w*12*bcd[0]*bcd[1] for bcd,w in rows),'1222':sum(w*4*bcd[0]**3 for bcd,w in rows)}
print("partition weights:",pw, "sum", sum(pw.values()))
ok &= pw=={'1114':19,'1123':-39,'1222':21}
# Other total degrees (not 7) of B(q(Y),q(Y')) do NOT cancel -- that is why [v^7] extraction is needed
for deg in range(4,25):
    acc=P(n,{})
    for (bcd,w) in rows:
        q,_=q0(*bcd,Y); qp,_=q0(*bcd,Yp); acc=acc+w*B(q,qp).homog(deg)
    if not acc.iszero(): print(f"  (info) degree {deg} part of L-row-sum of B is nonzero (killed by [v^7] extraction)")
print("ALL SIGNED-TABLE CHECKS PASS" if ok else "FAILURE")
