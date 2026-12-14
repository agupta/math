# AUDIT

| Part | Paper | Verdict | Lean |
|---|---|---|---|
| I | `papers/tate-gal-cochains.tex` | **MINOR CLARIFICATIONS** | §5.1 |
| II | `papers/weighted-counterexample.tex` | **ERRORS: one minor error, in an informal remark (W1)**; Theorem 1.1 and all proofs check out | Part II §W5 |
| III | `papers/gamma-positivity.tex` | see Part III | Part III |

Legend for every formalisation table:
- ✅ machine-checked from Mathlib, unconditionally (✅* = assembly checked given the listed inputs)
- 🔌 classical interface in `GalSinger/Interfaces.lean`
- 📄 paper step taken as an explicit hypothesis (not machine-checked)
- ❌ not formalised

---

# Part I — `papers/tate-gal-cochains.tex`

*Tate squares, Singer vanishing and Gal's conjecture* (A. Gupta, dated 13 Dec 2026).
Auditor pass: 13 Dec 2026, branch `lean/gal-singer`. Line numbers refer to
`gal-singer-flag-spheres/papers/tate-gal-cochains.tex` (805 lines).

## VERDICT: **MINOR CLARIFICATIONS**

No logical gap and no false step was found in the main line of argument
(Lemma 2.1 → Theorem 2.2 → Lemma 2.3 → Proposition 2.4 → Lemma 3.1 →
Theorem 3.2 → Theorem 1.2 → Proposition 4.1 → Lemma 5.1 → Lemma 5.2 →
Theorem 1.1). Every external theorem I could check is stated with hypotheses
that cover the way the paper uses it, including infinite-rank free groups and
characteristic 2. What remains is a list of clarifications about wording and
citation precision (§4 below). None of them changes a statement.

**Caveat on scope.** Theorem 1.1 settles Gal's γ-conjecture and the
Charney–Davis conjecture for flag $\mathbb F_2$-homology spheres. Theorem 1.2
proves the $\mathbb F_2$/$D_{kG}$ Singer vanishing (and $\ell^2$ Singer
vanishing) for aspherical PD complexes with groups in RAAGs. All of these are
long-standing open problems. The audit is one careful reading plus the checks
of external sources listed in §2. It does not replace independent expert
refereeing, and that refereeing is strongly recommended before any public
claim. The Lean 4 development on this branch targets the algebraic and
combinatorial core and the proof *architecture*. It will **not** give a
complete machine-checked proof of Theorem 1.1. §5 records exactly what is
machine-checked.

---

## 1. Requested audit items

### 1.1 Henneke–López-Álvarez, arXiv:2006.08454, Theorem 4.2 — infinite rank and characteristic 2

**Source read:** arXiv v2 (4 Nov 2020), HTML rendering. v1 numbering differs
from §3 onward because v2 split the former §3, so the citation should say
"v2".

* **Statement (v2, Thm 4.2, from verbatim fragments).** Let $G$ be an extension
  $1\to F\to G\to\mathbb Z\to 1$ "where $F$ is a free group". Then "for every
  division ring $E$ and every crossed product $E*G$, there exists a Hughes-free
  division $E*G$-ring of fractions $D$". Moreover "if there exists a universal
  division $E*G$-ring of fractions, then it is isomorphic to $D$". After the
  proof: "Thus, in our particular setting, $D_{E*G}$ is Hughes-free".
* **Rank.** There is no finite-generation hypothesis. HL §3 says "with $F$ a
  non-necessarily finitely generated free group". Their Thm 3.3 says
  "(not necessarily finitely generated)". HL remark that "free-by-cyclic" is
  usually reserved for f.g. $F$, and that remark is about terminology, not a
  hypothesis.
* **Characteristic.** Thm 4.2, Thm B and Prop 3.2 put no restriction on $E$.
  Characteristic 0 appears only in background remarks and examples (§1.4,
  §3.2) and in the remark that general Hughes-free *existence for group rings*
  is known in characteristic 0. That remark is not used here.
* **Dependency to record.** HL obtain the infinite-rank case of their K-theoretic
  input (Thm 3.3) from Brück–Kielak–Wu, *The Farrell–Jones conjecture for
  normally poly-free groups*, arXiv:1906.01360, Theorem A. In the finite-rank
  case it comes from their ref. [5]. This is a published input, but the paper
  should name it, because it is what makes the citation valid for
  infinite-rank kernels.
* **How the paper uses it (ll. 374–379).** For a nontrivial free group $F$
  (of *any* rank), $F$ maps onto $\mathbb Z$ with free kernel $K$. $K$ has
  infinite rank as soon as $\operatorname{rk}F\ge 2$, so infinite rank is
  needed **even for finitely generated $F$**. $E*F=(E*K)*\mathbb Z$ is a
  crossed product of the kind covered by Thm 4.2. $E*F$ is a fir, so it has a
  universal division ring of fractions (bullet 2), and Thm 4.2 identifies that
  ring with the Hughes-free one. The citation is **correct as used**.
* **Theorem 3.2 (ll. 437–466) and infinite rank.** The top quotient $F=G/N$
  may have infinite rank: subgroups of RAAGs give quotients that are arbitrary
  subgroups of free groups. Lemma 3.1 is applied to $S=E*F$ directly. Its
  inputs are: (i) $E*F$ is a fir (Bergman's coproduct theorem, no rank
  hypothesis); (ii) Cohn's universal localisation at full matrices (any
  semifir); (iii) HL Thm 4.2 (any rank, per above); (iv) Hughes uniqueness (any
  locally indicable group). None needs a finite basis. **No directed-union or
  finite-rank approximation is needed. The proof handles infinite rank
  cleanly.** Line 379 ("None of these free group assertions needs a finite
  basis") is accurate. Suggested clarification: cite "HL v2, Thm 4.2 and the
  paragraph after its proof; infinite-rank case via HL Thm 3.3 and
  Brück–Kielak–Wu".

### 1.2 Lemma 5.2 — stalks at non-$K$-rational points (ll. 705–727)

The proof does **not** base-change to $\overline K$. The question is whether the
stalk argument covers points of $Z=(\mathbb P^1_K)^j$ that are not
$K$-rational (and non-closed points). **It does.** Write $p_a$ for the image of
$p$ in factor $a$.

1. $x_v=\prod_a(y_a-c_vz_a)$. In a local trivialisation, the factor
   $y_a-c_vz_a$ vanishes at $p$ **iff $p_a$ is the $K$-rational point
   $(c_v:1)$**. If $p_a$ is a non-rational closed point or a non-closed point,
   then $y_a-c_vz_a$ is a unit at $p$ for every $v$, so factor $a$ is an
   "unused coordinate". The $c_v$ are distinct, so at most one $v$ claims each
   $a$, and the blocks $B_v=\{a: p_a=(c_v:1)\}$ are disjoint, as the paper
   says.
2. Choose affine coordinates per factor: $t_a=y_a/z_a-c_v$ if $a\in B_v$,
   otherwise $y_a/z_a$ or $z_a/y_a$ (a chart containing $p_a$). Then $p$ lies
   in $\operatorname{Spec}K[t_1,\dots,t_j]$, and $\mathcal O_{Z,p}$ is a
   **localisation** of $K[t_1,\dots,t_j]$ at the prime of $p$. This holds
   whatever the residue field of $p$ is. Locally $x_v=u_v\prod_{a\in B_v}t_a$
   with $u_v\in\mathcal O_{Z,p}^\times$ (and $x_v=u_v$ if $B_v=\varnothing$).
3. The units are removed by the diagonal change of basis (ll. 711–714). This
   uses the fine $\mathbb N^V$-grading: entries are $\lambda x^{\beta-\alpha}$,
   and the $u_v$ are central in $D\otimes_K\mathcal O_{Z,p}$.
4. Empty blocks: after inverting $x_E$ ($E=\{v:B_v=\varnothing\}$), the same
   rescaling exhibits the localised resolution as the Laurent extension of
   "$x_E\mapsto1$". That extension is faithfully flat, so the $x_E\mapsto1$
   complex is exact in positive homological degree (ll. 716–720). Checked.
5. Nonempty blocks: $K[t_{B_v}]$ is free over $K[\prod_{a\in B_v}t_a]$. The
   tensor product over $K$, the polynomial extension by unused coordinates and
   localisation are flat, so $K[x_{V\setminus E}]\to\mathcal O_{Z,p}$ is flat.
   The resolution consists of free $D[x]$-modules, hence free $K[x]$-modules,
   so exactness transfers (ll. 721–727). Checked.

Alternative, if one insists on $\overline K$: $Z_{\overline K}\to Z$ is
faithfully flat, so exactness of a complex of quasi-coherent sheaves could be
checked after base change. This is not needed.
**Clarification:** replace "If a factor specializes to $c_v$" (l. 706) by "If
the image of the point in factor $a$ is the $K$-rational point $(c_v:1)$". Add
one sentence: at a point whose image in a factor is not of this form, all
$y_a-c_vz_a$ are units and that factor's coordinate is unused. Exactness may be
checked at closed points.

The rest of Lemma 5.2 also checks out. The twist $\mathcal O(-1,1,3,\dots,2j-3)$
makes term $i<j$ have degree $-1$ on factor $a=i+1$. For $i\ge j$, factor $a$
has degree $2a-2i-3\le-3$, with $h^1=2(i-a+1)$, and Künneth gives
$\dim H^j=b_i\,2^jj!\binom ij$. The two hypercohomology spectral sequences of a
bounded Čech double complex then give the sign. The differentials are
right multiplication by matrices over $D\otimes_K\Gamma(\mathcal L^2)$, which
are $\mathcal O_Z$-linear, so everything happens inside quasi-coherent
$\mathcal O_Z$-modules.

### 1.3 Avramidi–Okun–Schreve (arXiv:2301.06112), Davis–Okun, Linnell, Jaikin-Zapirain

**AOS, arXiv:2301.06112 (v2, 17 Jan 2024; v2 "fixed a gap in Section 10, added Theorem 5.4", so cite v2).**

| Use in paper | AOS statement (v2) | Match |
|---|---|---|
| l. 351: §3 construction of $D_{kG}$, coset independence | §3 defines $D_{\mathbb FG}$ as "the division closure of $\mathbb FG$" in the Malcev–Neumann field of a bi-invariant order, and notes independence of the order via Hughes. | ✔ |
| ll. 474–476: RAAGs residually torsion-free nilpotent (Droms, Duchamp–Krob), "remark following Cor 3.7" | Remark after Cor 3.7: "Droms [26] and Duchamp–Krob [27] independently showed that RAAG's are residually torsion-free nilpotent", and the property passes to subgroups. | ✔ |
| ll. 487–490: $D_{kG}$-Betti number = infimum of normalised $k$-Betti numbers of finite covers | Thm 3.6: $G$ RTFN, $Y$ free cocompact $G$-complex, any field $\mathbb F$: $b^G_*(Y;D_{\mathbb FG})=\inf_{[G:H]<\infty} b_*(Y/H;\mathbb F)/[G:H]$, over **all** finite-index $H$. Cor 4.1 restates this for finite complexes $X$ with RTFN $\pi_1$. | ✔ |
| ll. 490–491: ordinary $\ell^2$-Betti number = rational infimum | Cor 4.1 with $\mathbb F=\mathbb Q$ gives $\underline\beta_*(X;\mathbb Q)=\beta^{\inf}_*(X;\mathbb Q)=b^G_*(\widetilde X;D_{\mathbb QG})$. Lück approximation gives $\underline\beta_*(X;\mathbb Q)=b^{(2)}_*(X)$ (AOS Cor 2.6; this is also the last equality of Cor 4.2). | ✔ (cite Cor 2.6) |
| ll. 492–494: $b_k(\cdot;\mathbb Q)\le b_k(\cdot;\mathbb F_2)$ on each cover | Both infima run over the same poset of all finite covers, so $b^{(2)}_p\le b_p^{D_{\mathbb F_2G}}$. | ✔ |

*Clarification:* Cor 4.2 is about sufficiently large primes $p$ and is not needed
for $p=2$. AOS leave $\mathbb F_2$ equality open (their Question 1.3), and the
paper uses only the inequality, which is valid. Cite "Thm 3.6, Cor 4.1 (with
$\mathbb F=\mathbb Q,\mathbb F_2$) and Cor 2.6".

**AOS, *Reflections on branched covers*, arXiv:2610.02723 (v1, 2 Oct 2026),**
cited at ll. 116–119. Verified in the PDF. Theorem 1.4: "The $\mathbb F_2$-Singer
conjecture holds for all PL flag triangulations of spheres if and only if it
holds for all minimal PL flag triangulations of even-dimensional spheres." The
introduction says "for odd $p$, the $\mathbb F_p$-version of the Singer
conjecture is false for certain $W_L$, where $L$ is a flag triangulation of
$S^6$", citing their earlier papers. ✔ This matches the paper's description.

**Davis–Okun, arXiv:math/0102104 (Geom. Topol. 5 (2001)),** cited at l. 115
(background) and l. 512 (cubical description). Abstract: a program for Singer's
conjecture for $\Sigma_L$, $L$ a triangulation of $S^{n-1}$, which "succeeds
when $n<5$" and implies Charney–Davis for flag $S^3$. Only background and
standard Davis-complex facts are cited. No theorem is invoked with hypotheses
to check. ✔

**Linnell; Jaikin-Zapirain.** **Neither is cited in `tate-gal-cochains.tex`.**
The bibliography (ll. 765–801) has nine entries: AOS, AOS26, Cohn, Connolly–Ranicki,
Davis–Okun, Eisenbud–Schreyer, Gal, Henneke–López-Álvarez, Hughes. Those
citations occur in `papers/hughes-singer.tex` (ll. 140–148, 268–270, 861–887)
and belong to that paper's audit. Remark: Jaikin-Zapirain's *universality of
Hughes-free division rings* (Selecta Math. 2021) would give a second,
independent route to "Hughes-free = universal localisation" for $E*F$. I did
not verify its statement verbatim, and the paper does not rely on it.

**Other external citations.**

| Citation | Where | Check |
|---|---|---|
| Gal, arXiv:math/0501046, Conj. 2.1.7 | l. 76 | Verified in the arXiv PDF: "Conjecture 2.1.7. If X is a flag GHS then all the coefficients of the γ-polynomial γ_X are nonnegative." Definition (2.1.5) of $\gamma_X$ agrees with (1.1). (The arXiv HTML rendering numbers it 0.0.15. That is a LaTeXML artefact.) Integral GHS ⇒ $\mathbb F_2$-homology sphere, so Thm 1.1 covers Gal's setting. ✔ |
| Hughes 1970; HL Def. 4.1 + following paragraph | l. 367 | HL v2: Def 4.1 has the same Hughes-free condition as ll. 359–363. The paragraph after it: "As proved by Hughes in [16], … it is unique up to $E*\Gamma$-isomorphism" (locally indicable Γ, no f.g. assumption). ✔ |
| HL §1 (Def 1.12 discussion; Prop 1.16); Cohn Ch. 7 | ll. 368–373 | HL §1.5: "for any division ring E and free group F, the crossed product E∗F is a fir", via Bergman's coproduct theorem. Prop 1.16: (pseudo-)Sylvester domains have a universal division ring of fractions isomorphic to the universal localisation at all full matrices. No rank hypothesis. *Clarification:* add "firs (indeed semifirs) are Sylvester domains" (Cohn 2006, Ch. 5/7; Dicks–Sontag 1978) so that Prop 1.16 applies. ✔ |
| Connolly–Ranicki, Adv. Math. 195 (2005), p. 236 | l. 309 | arXiv v2 (final version) defines $\widehat H^n(\mathbb Z_2;R)=\{a:\bar a=(-1)^na\}/\{b+(-1)^n\bar b\}$. The case $n=0$ is (2.6). ✔ for content. The journal page number 236 could not be checked from the arXiv text. |
| Eisenbud–Schreyer, arXiv:0712.1843 | l. 675 | Cited for the idea only (pairing resolutions with sheaves). No statement imported. ✔ |
| Cohn, *Free Ideal Rings and Localization* (2006), Ch. 7 | l. 373 | Standard: a semifir has a universal field of fractions, the localisation at full matrices. ✔ |

### 1.4 Line-by-line check (summary of findings)

✔ = checked, no issue. **C** = clarification recommended.

* **§1 (ll. 52–127).** Definitions of $F_X,h_X$ and (1.1). For $d=2m$,
  $(-1)^m h_X(-1)=\gamma_m$ ✔ (only the $j=m$ term survives at $t=-1$).
  Facet links $\{\varnothing\}$ have $\tilde H_{-1}=k$ ✔. Poly-free with
  infinite rank allowed (l. 107) ✔. *k*-PD defined for all local systems of
  $k$-spaces (ll. 108–110). Closed $k$-homology manifolds satisfy this by
  sheaf-theoretic duality ✔ **C**: cite (e.g. Bredon, *Sheaf Theory*, V.9, or
  Wall 1967) since it is applied to infinite-dimensional systems.
* **Lemma 2.1 (ll. 148–192).** (1): the top component of a δ-cycle is a
  $d$-cocycle. Downward induction only needs boundedness *below* ✔. (2):
  cone argument, and the filtration of the inverse via a primitive of $(a,0)$
  in cone degrees $\le s-1$ ✔. (3): bottom component, $\ker N=\operatorname{im}N$
  on free $k[C_2]$-modules ✔. (4): projection to $H^*(A)$. On $H\otimes H$ the
  squares of a homogeneous basis form a basis of $\ker N/\operatorname{im}N$.
  Additivity: $(z+z')^{\otimes2}-z^{\otimes2}-z'^{\otimes2}=\delta(z\otimes z')$
  for cocycles ✔. Independence of representative:
  $(dy)^{\otimes 2}=\delta(y\otimes dy+y\otimes y)$ ✔.
  Injectivity also has a basis-free proof: for $z\notin B^p$ choose
  $\varphi\in A^\vee$ with $\varphi\circ d=0$, $\varphi(z)=1$, supported in
  degree $p$. Then $\Phi=\varphi\otimes\varphi$ kills $\operatorname{im}\delta$
  and $\Phi(z\otimes z)=1$.
* **Theorem 2.2 (ll. 201–246).** Product cochains $=A\otimes A$ (P finite) ✔.
  Subdivision $C\to A\otimes A$ is an equivariant quasi-isomorphism ✔. An
  invariant simplex of the barycentric subdivision is a chain of invariant
  cells $\sigma\times\sigma$, so the fixed set is $\operatorname{sd}P$ ✔.
  The kernel of restriction is a sum of free pairs ✔. Composition and
  filtration bookkeeping ✔. **C** (cosmetic): the degree bound (2.2) uses only
  *injectivity* of the square (Lemma 2.1(4)). Surjectivity is needed only for
  the isomorphism (2.1) and Cor 2.5.
* **Lemma 2.3 (ll. 265–289).** Poincaré duality with local coefficients, then
  $C_*(\widetilde P)\otimes_kD$ with the diagonal action as a free resolution
  of ${}_{kG}D$. Freeness by untwisting ✔. Balancedness of
  $(x\otimes y)\otimes c\mapsto x\otimes(c\otimes y^*)$ checked explicitly ✔.
* **Prop 2.4 (ll. 291–304).** $q\le 2p<r$ ⇒ $H^q(P;\mathcal D\otimes\mathcal D)=0$
  ⇒ $H^p(P;\mathcal D)=0$. Duality kills $H_{r-p}$. The cochain complex is the
  involution-twisted $D$-dual of the chain complex: I checked that
  $(\delta f)_\sigma=\sum_\tau f_\tau a^*_{\sigma\tau}$ is the transpose-conjugate
  of $x\mapsto xA$ ✔.
* **(2.6) and Cor 2.5 (ll. 306–337).** $\mathcal T(D)$ is a left $D$-space
  under $d\cdot[a]=[dad^*]$: cross terms $dae^*+(dae^*)^*$ ✔, well defined on
  the quotient ✔. Truncation $\tau_{\le r}$ gives the equivariant
  quasi-isomorphism to $H^r[-r]$ ✔. Swap ↦ $*$ under $x\otimes y\mapsto xy^*$ ✔.
* **§3.1 (ll. 343–390).** $D_H$ is computed in $k((H))$ ✔. Coset independence
  ⇒ $D_G$ Hughes-free ✔. The opposite ring is Hughes-free: left and right
  independence of $u^n$ over $D_J$ agree because $u$ normalises $D_J$ ✔.
  Uniqueness gives the anti-automorphism, and its square fixes $kG$, hence
  $D_G$ ✔. Poly-free ⇒ locally indicable ✔. **C**: say explicitly that $D_{kG}$ is independent of
  the bi-order up to $kG$-isomorphism (Hughes uniqueness), as AOS §3 do. The
  paper uses arbitrary restricted or transported orders in Prop 4.1.
* **Lemma 3.1 (ll. 406–435).** Ring epimorphism: the set
  $\{a: a\otimes1=1\otimes a\}$ is closed under $+,\cdot,(\,)^{-1}$ ✔. $\operatorname{Tor}_1$:
  extensions of $D$-spaces are $D$-split because a universal localisation
  is characterised by $\Sigma$ acting bijectively on columns, and $S$-maps
  commute with the inverses ✔. $k$-duality ✔. Heredity of firs gives
  $\operatorname{Tor}_{\ge2}=0$ ✔. **C**: the $\operatorname{Tor}_1$ argument
  re-proves a known theorem (Schofield, *Representations of rings over skew
  fields*, 1985, Thm 4.7/4.8; Bergman–Dicks 1978). Cite it.
* **Theorem 3.2 (ll. 437–466).** Crossed product $S=E*F\subseteq D$ by
  disjoint supports ✔ (conjugation preserves $kN$, hence $D_N$). Hughes-free
  over $S$ by support in $k((\hat J))$ ✔. $kG\otimes_{kN}E\cong S$ ✔.
  $S\otimes^{\mathbf L}_{kG}S\simeq S\otimes^{\mathbf L}_{kN}E\simeq
  S\otimes_E(E\otimes^{\mathbf L}_{kN}E)\simeq S$, and the composite is
  multiplication ✔. Composition of homological epimorphisms ✔. Infinite rank:
  see 1.1 ✔.
* **Proof of Thm 1.2 (ll. 470–497).** RAAG poly-free via HNN/Bass–Serre ✔.
  Subgroups inherit bi-orderability, RTFN, and poly-freeness via Nielsen–Schreier ✔.
  AOS comparison ✔ (see 1.3; **C** on citing Cor 2.6). Finite covers of
  $k$-PD complexes are $k$-PD complexes, and $b^{(2)}$ is multiplicative ✔.
* **§4, Prop 4.1 (ll. 500–600).** $\Sigma_X$ is CAT(0) (Gromov link condition) ✔.
  $G$ acts freely on cubes ✔. $P_X\to$ Salvetti is a local isometry with full
  link image by flagness ✔. Cube-to-vertex-sum map, split by distinguished
  vertices ✔. Opposite facets sum to the cube sum (uses commuting $s_v$,
  $v\in F$) ✔. $\dim I_F=2^{n-|F|}$ ✔. Double cosets: $G\cap(W_A\times W_Y)=1\times G_Y$ ✔.
  $kW_A\cdot e_A=k\,e_A$ ✔. Free extension of scalars from
  $D_{wG_Yw^{-1}}$ ✔. Rank 0 ✔.
* **Remark 4.3 (ll. 602–610).** $(-1)^m 2^nF_X(-1/2)=2^{n-d}\gamma_m$ ✔.
* **Lemma 5.1 (ll. 628–669).** $M$ is a module and squarefree ✔, finitely
  generated by squarefree degrees ✔, graded Nakayama ✔. Koszul complex:
  degrees with a coordinate $\ge2$ are cones of isomorphisms ✔. Squarefree
  degree $V\setminus A$ gives exactly Prop 4.1's complex ✔. Hilbert series ✔.
  $z^nF_X\big(\tfrac{1-z}{2z}\big)=z^s\Gamma_X\big(\tfrac{1-z^2}{4}\big)$ ✔.
* **Lemma 5.2 (ll. 679–748).** See 1.2 ✔, **C** on wording at l. 706.
  $D((t))$ is a division ring with infinite centre, free over $D$ ✔.
* **Proof of Thm 1.1 (ll. 750–762).** $\sum_i(-1)^ib_i(1-u)^i=N\Gamma(u/4)$, so the
  coefficient of $u^j$ is $\sum_{i\ge j}(-1)^{i-j}\binom ijb_i=N\gamma_j/4^j$ ✔.
  $\gamma_0=h_0=1$ ✔. $\dim\mathbb H^0=2^jj!\,c_j=2^{n-j}j!\,\gamma_j$ ✔.
  Note: (5.1) alone already forces the γ-expansion of $h_X$, so this step
  needs no separate Dehn–Sommerville input.

---

## 2. External-source access log

* HL arXiv:2006.08454 v2: HTML read (abs + three chunks). PDF stream not text-readable.
* AOS arXiv:2301.06112 v2: HTML read (up to ≈120k chars).
* AOS26 arXiv:2610.02723 v1: abstract, and Theorem 1.4 + introduction extracted from the PDF.
* Gal arXiv:math/0501046 v1: Conjecture 2.1.7 extracted from the PDF.
* Connolly–Ranicki arXiv:math/0304016 v2: HTML introduction; journal page not checked.
* Davis–Okun arXiv:math/0102104: abstract.
* Not accessed: Hughes 1970 (paywalled; uniqueness checked via HL's restatement), Cohn 2006 (book),
  Jaikin-Zapirain 2021 (not cited by the paper).

## 3. Errors / gaps found

**None.** No step needs repair. No unstated hypothesis was found that is not
already implied by the stated definitions.

## 4. Recommended clarifications (non-blocking)

| # | Location | Recommendation |
|---|---|---|
| C1 | ll. 374–379 | Cite "HL v2, Thm 4.2 and the paragraph following its proof". Note that the infinite-rank kernel case rests on HL Thm 3.3 / Brück–Kielak–Wu, arXiv:1906.01360. |
| C2 | ll. 368–373 | Add "semifirs are Sylvester domains" (Cohn; Dicks–Sontag) to justify applying HL Prop 1.16. |
| C3 | l. 706 | "specializes to $c_v$" → "has image the $K$-rational point $(c_v:1)$ in factor $a$". Add that all other factors are unused coordinates (covers non-rational and non-closed points). |
| C4 | ll. 343–351, 538, 595–598 | State that $D_{kG}$ is independent of the bi-order up to $kG$-isomorphism (Hughes uniqueness). |
| C5 | ll. 487–491 | Cite AOS v2 Thm 3.6, Cor 4.1 and Cor 2.6 (Lück approximation). Cor 4.2 concerns large primes only. |
| C6 | ll. 418–434 | Cite Schofield 1985 (Thm 4.7) / Bergman–Dicks 1978 for $\operatorname{Tor}_1^S(S_\Sigma,S_\Sigma)=0$. |
| C7 | ll. 108–111, 274 | Cite a reference for twisted Poincaré duality of closed $k$-homology manifolds with arbitrary (infinite-dimensional) local systems. |
| C8 | ll. 239–245 | Optional remark: (2.2) needs only injectivity of the square map. |
| C9 | l. 309 | Journal page 236 of Connolly–Ranicki could not be verified. The content matches CR's $\widehat H^0(\mathbb Z_2;R)$. |
| C10 | bibliography | Cite arXiv versions (HL v2, AOS v2), since theorem numbering differs between versions. |

## 5. Formalisation status (Lean 4 v4.28.0, Mathlib v4.28.0)

### 5.0 Summary and an honest caveat

`bash scripts/release.sh` passes. It checks the toolchain and Mathlib pins,
that no file contains `sorry`/`admit`/`axiom`, `lake build`, and
`lake env lean -DwarningAsError=true Checks.lean`. Every theorem audited in
`Checks.lean` (one `#print axioms` line each) depends only on `propext`,
`Classical.choice` and `Quot.sound`; `thm_3_2` needs only `propext` and
`Quot.sound`.

**The Lean development does not prove Theorem 1.1 or Theorem 1.2
unconditionally.** It machine-checks the algebraic core of the paper:
- §2 Tate cohomology;
- the γ-algebra of §5;
- poly-free ⇒ locally indicable;
- the involution argument;
- the Tate module.

It also machine-checks the logical assembly of the proofs. Everything else
enters as an explicit hypothesis of one of two kinds:

* 🔌 **classical interface**: a `structure` in `GalSinger/Interfaces.lean`
  with a bibliographic citation. These are published results not in Mathlib.
* 📄 **paper step, not machine-checked**: a `structure` passed as a
  hypothesis and labelled in its docstring as a step of *this* paper. The
  project rule requires every novel step to be proved from Mathlib, and these
  steps **cannot meet it**. Each needs mathematical infrastructure that does not
  exist in Mathlib v4.28.0:
  - balanced tensor products and `Tor` over noncommutative rings;
  - crossed products, universal localisation, Malcev–Neumann series;
  - simplicial cochains with local coefficients, Poincaré duality complexes;
  - Davis complexes, cubical chains, sheaf cohomology on `(ℙ¹)^j`.

  They are **not** postulated. Each theorem that needs one takes it as an
  explicit argument. Each is listed below so a reader knows exactly what remains
  unchecked.

A further limitation applies to every 🔌/📄 structure that speaks about
geometric objects (`P`, `𝓜`, `D`, `Tor`). Lean cannot express that the
`GradedComplex` `A` *is* `C*(P; 𝓜)`, or that `TorV i` *means*
`Tor_i^{kG}(D,D) = 0`. That correspondence is stated in the docstrings and is
not checked.

Legend:
- ✅ machine-checked from Mathlib, unconditionally
  (✅* = assembly checked, given the listed 🔌/📄 inputs)
- 🔌 classical interface
- 📄 paper step taken as a hypothesis
- ❌ not formalised

### 5.1 `tate-gal-cochains.tex`

| Paper item | Lines | Status | Lean |
|---|---|---|---|
| Total Tate complex `δ = d + N`, `δ² = 0`, filtration `F_s` | 133–146 | ✅ | `TateComplex.δ_δ`, `GradedComplex.Fil` (`TateComplex.lean`) |
| Lemma 2.1(1) | 151, 166–170 | ✅ | `TateComplex.fil_exact` |
| Lemma 2.1(2), both directions with filtrations | 152–153, 172–179 | ✅ | `TateHom.cone`, `cone_acyclic`, `injective_of_quasiIso`, `surjective_fil_of_quasiIso` |
| Lemma 2.1(3) | 154, 181–182 | ✅ | `TateComplex.exact_of_free`, `exact_N_of_free_pairs` |
| Lemma 2.1(4): `z ↦ z⊗z` lands in `F_{2i}`, is additive mod `im N`, and is injective on `⊕ H^i(A)` | 155–161, 183–191 | ✅ | `tensorSquare`, `sq_mem_Fil`, `sq_cycle`, `sq_add`, `sq_coboundary`, `GradedComplex.sq_injective` (`TateSquare.lean`; proof basis-free via a detecting functional, valid over any field of char. 2) |
| Lemma 2.1(4): surjectivity | 155–161, 183–191 | ❌ | Needed only for the isomorphism (2.1) and Cor 2.5, not for (2.2) or anything downstream. Note: over a general field of char. 2 the square is only Frobenius-semilinear and is onto exactly when `k` is perfect. The paper fixes `k = 𝔽₂` (l. 56, used at l. 189), so the statement is correct as written. |
| Thm 2.2: injectivity of (2.1), filtration bound, degree bound (2.2), from the cochain model | 214–245 | ✅* | `DiagonalModel.restrict_injective`, `restrict_surjective`, `transfer`, `square_detects`, `degree_bound` |
| Existence of the cochain model: subdivision quasi-isos; restriction to the diagonal with free-pair kernel | 215–243 | 🔌 | `Interfaces.SteenrodDiagonal` (Spanier Ch. 4; Whitehead Ch. VI; Steenrod–Epstein Ch. VII) |
| Lemma 2.3 (direction used) | 265–289 | 🔌 | `Interfaces.TorIdentification` |
| Poincaré duality with local coefficients | 298 | 🔌 | `Interfaces.LocalCoefficientDuality` (Wall 1967; Brown VIII.10) |
| Cochains are the `D`-dual of chains | 299–302 | 🔌 | `Interfaces.CochainChainDuality` (classical duality over a division ring; the involution bookkeeping is routine) |
| **Prop 2.4** | 291–304 | ✅* | `prop_2_4`, `cohomVanishes_of_tor` (`DiagonalSinger.lean`) |
| Tate module (2.3): well defined, a left `D`-module, cross terms are traces, functorial and semilinear | 306–316 | ✅ | `TateModule`, `instModuleTateModule`, `conj_add_sub_mem`, `tateMap`, `tateMap_smul`. No characteristic or division hypothesis is needed. |
| Cor 2.5: "`r` odd ⇒ all `H_p(P;D)` vanish" | 325 | ✅* | `homology_vanishes_of_odd` |
| Cor 2.5: the isomorphism `⊕H^p ≅ 𝕋(D)` | 318–337 | ❌ | Needs Lemma 2.1(4) surjectivity and the identification of `H^r` with `D`. |
| Hughes-free division ring of fractions of `kG` | 358–363 | ✅ (definition) | `Interfaces.IsHughesFreeFractions` |
| Hughes uniqueness | 365–367 | 🔌 | `Interfaces.HughesUniqueness` (Hughes 1970; HL Def. 4.1 ff.) |
| `D_G` and its opposite are Hughes-free | 343–351, 384–386 | 🔌 | `Interfaces.MalcevNeumannClosure` (Malcev 1948; Neumann 1949; AOS §3) |
| Poly-free ⇒ locally indicable | 381–383 | ✅ | `PolyFreeSeries.locallyIndicable` (Mathlib Nielsen–Schreier; uses no finiteness) |
| The anti-involution of `D_G` extending inversion; its square is the identity | 384–390 | ✅* | `antiHom_involutive` (✅), `exists_involution` (from 🔌 Hughes + Malcev–Neumann and ✅ local indicability) |
| Fir / universal localisation, HL Thm 4.2, heredity | 368–378 | 🔌/📄 | Inside `HomEpiStep` (not expressible in Mathlib) |
| Homological epimorphisms compose | 394–404 | 📄 | Inside `HomEpiStep` |
| **Lemma 3.1** | 406–435 | 📄 | `HomEpiStep.step` |
| Base change `S ⊗^L_{kG} S ≃ S` | 453–463 | 📄 | `HomEpiStep.step` |
| **Thm 3.2**: induction along the series | 437–466 | ✅* | `thm_3_2` |
| Thm 1.2 (Singer conclusion: RAAG properties, AOS Betti comparisons) | 470–497 | ❌ | Not assembled. |
| **Prop 4.1** (cubical chains on links) | 555–610 | 📄 | Part of the `paper` hypothesis of Thm 1.1 |
| Lemma 5.1 (pure resolution): its output, the Hilbert-numerator identity `N Σ_F 2^{-#F} z^{n-#F} (1-z)^{#F} = Σ_i (-1)^i b_i z^{s+2i}` with `b_i = 0` for `2i > d` | 628–670 (identity at 661–668) | 📄 | `FinComplex.PureResolutionOutput` |
| Lemma 5.2 (positivity): its output, integrality and sign of the hyper-differences | 679–727 | 📄 | `FinComplex.PositivityOutput` |
| From the numerator identity: `h_X`, its γ-expansion (so (1.1) needs no separate Dehn–Sommerville input) and the formula `N γ_j / 4^j = Σ_i (-1)^{i-j} C(i,j) b_i` | 61–68, 632, 661–668, 750–755 | ✅ | `hPoly_eq_of_numerator`, `hPoly_expansion`, `gamma_formula`, `gamma_eq_of_expansion` (`PureGamma.lean`) |
| **Thm 1.1**: `γ_j ≥ 0` | 750–762 | ✅* | `gal_conjecture_flag_spheres` (given `paper : IsFlagF2HomologySphere d → GalSingerInputs d`) |
| Charney–Davis `(-1)^m h(-1) = γ_m ≥ 0` | 77–78 | ✅* | `charneyDavis_eq_gamma` (✅), `charney_davis_conjecture` |
| Remark 4.3 | 602–607 | ✅ | `remark_4_3` |
| Consistency: the hypotheses are inhabited | — | ✅ | `pentagonInputs`, `pentagon_gamma_one` (`Examples.lean`): the pentagon, `N = 32`, `b = (40, 8)`, `γ₁ = 1` |

**What a skeptic should take from this table.** The novel *algebra* of
§2 and §5 is machine-checked. These are the Tate-cohomology lemma, the
detection of classes by squares, the degree bound from a diagonal model, and
the passage from a pure resolution with positive hyper-differences to `γ ≥ 0`.

The novel *geometric and ring-theoretic inputs* are **not** machine-checked:
- Prop 4.1;
- Lemmas 5.1 and 5.2;
- Lemma 3.1 and the base change in Thm 3.2.

They are visible as explicit hypotheses. The Phase 1 audit (§§1–4) found
no error in them, but that audit is a human-style reading, not a proof check.


---

# Part II — `papers/weighted-counterexample.tex`

*Infinitely many pieces for a weighted Atiyah kernel* (A. Gupta, dated 13 Dec
2026, 396 lines). Line numbers refer to the `.tex` file.

**How this audit was done.**
- An independent referee pass read every line and recomputed every explicit
  identity exactly, at about 4,100 rational `q` and all breakpoints.
- Lemma 3.1's finite block model was checked by brute force.
- The whole pipeline was tested on Haar-random finite projection models: 14
  cases agree exactly with (1.1). Finite models only give lower bounds, so this
  is evidence, not proof.
- I then re-verified the error W1 myself against l. 62, recomputed sample
  values (e.g. `f(1/5) = 7/9`), and machine-checked every elementary claim about
  the closed form in Lean (§W5).

## VERDICT: **ERRORS — exactly one, minor, in an informal remark**

Theorem 1.1, the comparison lemma (Lemma 2.1), the chain lemma (Lemma 3.1), the
chain decomposition, the tensor-product calculation and the continuity argument
all check out. **No GAP was found.** The single error is in the remark after
Theorem 1.1 (W1). It does not affect the abstract or any theorem.

## W1. ERROR (minor), ll. 66–68

> "No finite list of rational functions can give its values on any one-sided
> neighborhood of $q=1$"

This is **false for right-hand neighbourhoods.** On `[1, 1+δ)` the theorem
itself (l. 62) gives the single rational function `f(q) = (q−1)/(q+1)`.

The claim is **true for every left neighbourhood** `(1−δ, 1)`, and hence for
every two-sided neighbourhood. That is what the abstract (ll. 29–30) needs.

- **Fix:** replace "any one-sided neighborhood" with "any left neighborhood
  `(1−δ, 1)`".
- **Lean:** both facts are machine-checked. `F_not_finitely_rational` covers
  left neighbourhoods; `F_right_rational` shows a single rational function works
  on the right.

## W2. Other findings

| # | Kind | Lines | Finding |
|---|---|---|---|
| W2.1 | CLARIFICATION | 69–71 | The argument should say explicitly why finitely many functions cannot suffice. `(1−δ,1)` contains infinitely many whole pieces. On each piece, pigeonhole and the finite zero set force some list member to agree identically. The piece functions are pairwise distinct (in `q`, the `q²`-coefficient of `(1+q)²f` is `−(n²+3n+3)`). Machine-checked as `F_not_finitely_rational`. |
| W2.2 | UNSTATED HYPOTHESIS (convention) | 50–53, 94–98 | Three conventions are never written out: the Hecke relation `(T_s−q)(T_s+1)=0`, the weighted inner product on `L²_q W`, and the trace `τ(T_w)=δ_{w,1}`. The identification `s ↦ (1−q+2T_s)/(1+q)` is only implicit, through `P_s = (q−T_s)/(1+q)`. **Under the opposite weight convention (`q ↔ 1/q`) the two branches of Theorem 1.1 swap**, so the convention must be stated. The theorem depends on `q` only through `p = τ(P_s) = q/(1+q)`. |
| W2.3 | CITATION (partly unverified) | 51, 73–80, 390–393 | Okun–Scott arXiv:1202.6285: the title, authors and abstract were verified on arXiv. Three things were not: the journal reference; the "§2" identification; and that "p. 9" states the right-angled weighted Atiyah conjecture in the quoted form (piecewise-constant integer numerators, no finiteness convention). The arXiv paper concerns the infinite dihedral group, so the right-angled formulation may belong to a different Okun–Scott paper (the sibling `weighted-atiyah.tex` cites one). This affects only the interpretive discussion at ll. 73–90. |
| W2.4 | CLARIFICATION | 216, 225–233 | "Until the end of the proof" is ambiguous. The standing assumption (`p` rational, `p < 1/2`) actually runs to l. 365. Lemma 3.1's proof needs `pN ∈ ℤ`, but its statement does not say so. |
| W2.5 | CLARIFICATION | 255–257, 280 | Two standard facts are used without mention: Kaplansky's formula `τ(P₁∨P₂)+τ(P₁∧P₂) = τ(P₁)+τ(P₂)`, and `dim cl(A+B) = dim A + dim B − dim(A∩B)`. |
| W2.6 | CLARIFICATION | 367–375 | The `p > 1/2` case uses `ker(Q₁−Q₂) = (Q₁∧Q₂) ⊕ (Q₁^⊥∧Q₂^⊥)`, with the second summand zero by Lemma 2.1 on complements. It also uses the analogue of (4). Neither is stated. |
| W2.7 | CLARIFICATION | 83–86 | The deduction from the 8-weight conjecture to the equal-weight line is implicit. Locally finite or locally bounded numerators near `(1,…,1)` give finitely many quadratics near `q = 1` on the diagonal. |
| W2.8 | CLARIFICATION | 377–384 | Continuity uses, without saying so, that the kernel dimension depends only on the joint `*`-distribution of the eight projections. "Finite tracial algebra" means a finite von Neumann algebra. |
| W2.9 | CLARIFICATION | 128–134 | Lemma 2.1 should state its scope: a noncommutative polynomial with complex matrix coefficients, and `p_i N ∈ ℤ`. |
| W2.10 | CLARIFICATION | passim | Several symbols are overloaded. `N` is both a matrix size and an algebra. `W` is the group, the subspaces `W_m` and the products `W_J`. `B` names two different things. |
| W2.11 | CLARIFICATION | 337–343 | The transpose-over-the-opposite support argument is correct but compressed. |

## W3. Line-by-line summary

| Lines | Claim | Status |
|---|---|---|
| 27–36 | Abstract | ✔ (left neighbourhoods suffice, and every neighbourhood of 1 contains one) |
| 41–53 | `W` = RACG of `K_{4,4}`; `U, V, A_i, A`; Hecke identification | ✔, but the convention is implicit (W2.2) |
| 55–63 | Theorem 1.1 | ✔ (both forms of (1.1) agree; the `q ≥ 1` branch is consistent with the finite models) |
| 65–66 | A different quadratic on each piece | ✔ (`pieceA_injective`) |
| 66–68 | "any one-sided neighbourhood" | **✘ W1** |
| 68–71 | Arbitrary selection rule | ✔, terse (W2.1) |
| 73–90 | Relation to the right-angled weighted Atiyah conjecture | ✔ mathematically (`F_eq_integer_form`, `F_not_bounded_integer_form`); citation unverified (W2.3) |
| 94–120 | Trace and dimension conventions; freeness; rank–nullity without closed range | ✔ |
| 128–211 | Lemma 2.1 (comparison with finite systems) and its proof | ✔ (W2.9) |
| 216–296 | Lemma 3.1 (`d_m = (1−ma)₊`), finite block model, the spaces `W_m`, `c_m = Δ²d`, density and injectivity of `B`, `B_P` | ✔ (W2.4, W2.5) |
| 300–361 | Tensor-product calculation, (4), commuting squares, kernel `= a + Σ c_m d_m` | ✔ (W2.11) |
| 363–365 | Only `c_n`, `c_{n+1}` survive | ✔ (`cChain_mul_dChain`, `chain_sum_eq_fa`) |
| 367–375 | `p > 1/2` branch | ✔ (W2.6) |
| 377–387 | Continuity in `p`; limit 0 at `q → 1⁻` | ✔ (W2.8; `fa_bounds`) |

## W4. Citations

There is one reference, [OS] = Okun–Scott, arXiv:1202.6285. Its title, authors
and abstract were verified; the rest is in W2.3.

## W5. Formalisation (`GalSinger/WeightedCounterexample.lean`)

| Paper item | Lines | Status | Lean (`WeightedCounterexample.lean`) |
|---|---|---|---|
| The two expressions in (1.1) agree | 58–60 | ✅ | `fa_eq_piece` |
| A different quadratic in `a` on each `1/(n+1) < a < 1/n` | 65–66 | ✅ | `fa_eq_pieceA`, `pieceA_injective` |
| No finite list of rational functions in `q`, with an arbitrary choice rule, gives `F` on any `(1-δ, 1)` | 66–71 | ✅ | `F_not_finitely_rational` |
| The pieces have the integer form `N₀ + N₁/(1+q) + N₂/(1+q)²` | 80–84, 87–88 | ✅ | `F_eq_integer_form` (`N₀ = -(n²+3n+3)`, `N₁ = 4(n+1)²`, `N₂ = -4n(n+1)`) |
| Locally bounded integer numerators are impossible | 84–85 | ✅ | `F_not_bounded_integer_form` |
| The formula changes accumulate at `q = 1`, where `F → 0` | 32, 62 | ✅ | `fa_bounds` (`a ≤ fa a ≤ a + a²/4`) |
| W1: on right neighbourhoods a single rational function works | 62 vs 66–68 | ✅ | `F_right_rational` |
| The chain decomposition `a + Σ_{m≥1} c_m d_m` evaluates to (1.1); only `c_n d_n` survives | 356–365 | ✅ | `dChain`, `cChain`, `cChain_mul_dChain`, `chain_sum_eq_fa` |
| **Theorem 1.1**: `f(q) = F(q)`, with `f` the weighted von Neumann kernel dimension | 55–63, §§2–4 | ❌ | Mathlib has no Hecke–von Neumann algebras or `L²`-dimension. Only the closed form `F` is formalised; the identification `f = F` is not. |
