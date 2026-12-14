# Independent audit: `templates.tex`, `polarized.tex`, `gaps.tex`

Auditor: independent mathematical audit carried out on 2026-12-13 for branch
`lean/poly-szemeredi`. All line numbers refer to the files in
`polynomial-szemeredi/papers/` as committed in `c56ff36`.

## 0. Verdicts at a glance

| Paper | Verdict | One-line reason |
| :--- | :--- | :--- |
| `templates.tex` | **MINOR CLARIFICATIONS** | No mathematical gap found. The KKL growing-coefficient application is correct against the exact v3 statement. The LSS paraphrase, the KKL version pin and two implicit steps need to be written out. |
| `polarized.tex` | **MINOR CLARIFICATIONS** | The algebraic separation `A_i = 3 < 4 = Π_i` is correct: the signed table was checked exactly by computer and the Walsh lemma and digit arguments by hand. **The counterexample is not explicit.** It exists by a probabilistic construction with at least `2^87` positions (see §3.3). |
| `gaps.tex` | **SOLID** | Lemma 2.1 and the `⌊(3A−1)/2⌋` upper bound were checked line by line; the `h = 2` case is **formalized** (`GapsStepTwo.lean`: `leading_form_mem_ideal`, `two_sample_degree_le`). Lemma 3.1 was checked numerically for `(m,E) = (4,12), (5,15), (4,13)`. |

No paper has a `GAP FOUND` verdict. The most important finding for the
formalization plan is not an error in the papers. It concerns the task
description: the `polarized.tex` gap example is **not** a finite explicit
rational matrix that can be checked by exact linear algebra (§3.3, §5).

---

## 1. External citations (exact statements checked against arXiv TeX sources)

The TeX sources were downloaded from arXiv on 2026-12-13 and the statements
read verbatim:

* KKL: `arXiv:2407.08636v3` (21 Jan 2026, "to appear in Adv. Math.").
* LSS: `arXiv:2402.17994v3` (10 Aug 2024).
* Leng: `arXiv:2312.10772v5` (12 Aug 2024).

### 1.1 Kravitz–Kuca–Leng, Theorem 1.6 (`arXiv:2407.08636v3`, label `T: single box norm bound`)

Numbering was checked in v3. A single counter is shared by theorems,
corollaries and examples, giving Thm 1.1, Ex 1.2, Cor 1.3, Ex 1.4, Ex 1.5,
**Thm 1.6**, Cor 1.7, ….

Exact content:

* Fix `d, ℓ, D ∈ ℕ` and `T > 0`. There exist `t = O_{d,ℓ}(1)` and
  `C = O_{d,ℓ,D,T}(1)`.
* Let `K, N, V ∈ ℕ` and `δ > 0` with `Cδ^{-C} ≤ K ≤ T (N/V)^{1/d}`.
* Let `P_j(z) = Σ_{i≤d} β_{ji} z^i ∈ ℤ^D[z]`, with every coordinate of every
  coefficient in `[±V]`. Constant terms are allowed and need not vanish, and
  there is no distinctness or independence hypothesis. `P_0 = 0`.
* For 1-bounded `f_0..f_ℓ : ℤ^D → ℂ` supported on `[N]^D`, the hypothesis is
  `|Σ_x E_{z∈[K]} f_0(x) Π_j f_j(x+P_j(z))| ≥ δ N^D`.
* The conclusion holds **for every** `j ∈ [0,ℓ]`:
  `‖f_j‖^{2^{ℓt}}_{{(β_{j,d_{jj'}} − β_{j',d_{jj'}})·[±K^{d_{jj'}}] : j'≠j}^t} ≥ C^{-1} δ^C N^D`,
  where `d_{jj'} = deg(P_j − P_{j'})`.
* Box norms (KKL eq. (19)–(21)) average the difference of two independent
  uniform elements of each multiset. This matches `templates.tex` l.1019–1024.

**Audit item 1 (growing coefficients).** `templates.tex` Lemma 7.1
(l.986–1016) holds `t_2..t_m` fixed and applies the theorem in `t_1` with
`D = 1`, `K = T_ours`, `N = H' ≍ H/q` and `V = ⌈C_Q P^{d−1} T^d⌉`.

* Coefficient bound. The coefficients of `Q_j(b+PAt)/P` in `t_1`, including
  the constant term, are `≤ C_Q P^{d−1}T^d` (l.994–996). They are integral
  because `P | Q_j(b)` and `Q_j ∈ ℤ[y]`. **Verified.**
* Upper length condition. `K ≤ T_KKL (N/V)^{1/d}` is equivalent to
  `T^d · C_Q P^{d−1} T^d ≤ T_KKL^d · H'`. This follows from
  `(pq)^d T^{2d} ≤ H` and `q P^{d−1} ≤ P^d` once `T_KKL^d ≥ C_Q·O(1)`
  (l.1005–1010). **Verified.** `T_KKL` is a constant fixed by the list.
* Lower length condition. `K ≥ Cδ^{−C}` follows from the hypothesis
  `T ≥ C(P/η)^C` with `δ = η/2`. **Verified.**
* Uniformity in `P`. KKL's `t` and `C` depend only on `(d, ℓ, D, T_KKL)`, and
  `V` enters **only** through the upper length condition. So the polynomial
  loss `c_1 η^{C_1}` in (7.1) is independent of `P`. This is exactly the
  requirement stated at l.968–969. **Verified.**
* Directions. The leading coefficient of `(Q_j − Q_{j'})(b+PAt)/P` in `t_1` is
  `F_a(Ae_1) P^{a−1}`, where `F_a` is the top form of `Q_j − Q_{j'}` and
  `F_a(Ae_1)` is a fixed nonzero integer by the choice of `A` (l.640–642,
  997–999). This gives the progressions `cP^{l−1}[±T^l]` of l.1021–1024.
  **Verified.**
* Compatibility with the five-fold logarithm. Because the Lemma 7.1 loss is
  `P`-independent, `τ^{-1} ≤ E_3` uniformly over all rounds (l.1125–1130), and
  the bookkeeping of §8 closes at `E_5` (see §2.6). **Verified.**

*Clarification requested (minor).* Cite "Theorem 1.6 of `arXiv:2407.08636v3`"
explicitly. Numbering in v1/v2 was not checked.

### 1.2 Leng–Sah–Sawhney, Theorem 1.2 (`arXiv:2402.17994v3`, label `thm:main`)

Exact content: fix `δ ∈ (0,1/2)`. If `f : [N] → ℂ` is 1-bounded and
`‖f‖_{U^{s+1}[N]} ≥ δ`, then there are a degree-`s` nilmanifold `G/Γ` of
complexity `≤ M` and dimension `≤ d`, a `K`-Lipschitz `F`, and a polynomial
sequence `g` with `|E_{n∈[N]} f(n) \overline{F(g(n)Γ)}| ≥ ε`. Here
`d ≤ log(1/δ)^{O_s(1)}` and `ε^{-1}, K, M ≤ exp(log(1/δ)^{O_s(1)})`. The
`U^{s+1}[N]` normalization is by cyclic zero-extension divided by `‖1_{[N]}‖`
(Def. 1.1), which is the same as `templates.tex` l.296–299.

**Finding T-1 (minor; `templates.tex` l.300–307).** The paraphrase in
`templates.tex` is not literally the theorem. It adds:

* "real 1-bounded" input and nilsequence. LSS has complex `f`, complex
  `K`-Lipschitz `F` and `‖F‖_∞ ≤ K`.
* "on an interval `I` … after rotation and rescaling". LSS is stated on `[N]`.
* `τ ≤ 1/2` instead of `τ < 1/2`.

Each change is a routine reduction:

* Divide `F` by `K`.
* For real `f`, one of `±Re F` or `±Im F` captures half the correlation.
* Translate or reindex progressions to `[N]`. Polynomial sequences stay
  polynomial and the nilmanifold is unchanged.
* Every loss is `exp(−log(1/δ)^{O(1)})`.

The exponents in the paraphrase are correct. These reductions should be
stated in §2.

### 1.3 Leng, Theorem 4 (`arXiv:2312.10772v5`, label `t:mainresult1`)

Exact content:

* Setup: `δ ∈ (0,1/10)`; **multi-parameter** box `[N_1]×…×[N_ℓ]` with
  unequal sides; degree-`k` filtration and `s`-step `G`; `F` is `M`-Lipschitz
  with a nonzero `G_{(s)}` vertical frequency `ξ`, `|ξ| ≤ M/δ`.
* Hypothesis: `|E F(g(n)Γ)| ≥ δ`.
* Conclusion: either `min N_i ≤ (M/δ)^{O_{k,ℓ}(d^{O_{k,ℓ}(1)})}`, or there are
  `0 < r ≤ dim G/[G,G]` horizontal characters of **size**
  `≤ (M/δ)^{O_{k,ℓ}(d^{O_{k,ℓ}(1)})}` with
  `‖η_i∘g‖_{C^∞[N⃗]} ≤ (M/δ)^{O_{k,ℓ}(d^{O_{k,ℓ}(1)})}` and `ξ` killing
  `s`-fold commutators of `∩ ker η_i`.
* Lemma "Expansion into functions with vertical frequency"
  (`l:nilcharacters`, Appendix A) gives the vertical Fourier expansion with
  `(δ/(QL))^{−O_k(d^{O(1)})}` pieces.

**Finding T-2 (no issue).** The character criterion of `templates.tex`
l.266–293 is a correct consequence:

* The multi-parameter, unequal-sides form, the height bound and the
  `R^{(1+l)^C}` shape all match (`l` = dimension).
* Constants depend on `(k, ℓ)`, which are bounded in every application
  (l.229–230).
* The zero-frequency piece descends to `G/G_{(s)}` and is iterated at most
  `s` times, as the paper says.

---

## 2. `templates.tex`: line-by-line check of §§1–8

### 2.1 §1 reductions (l.187–210): verified

* Passing to `Q_j(𝐛+b𝐲) ∈ ℤ[𝐲]` works by pigeonhole on residues of roots
  modulo `n!`, and joint intersectivity is preserved.
* A common zero over `ℚ̄` follows from the weak Nullstellensatz: clearing
  denominators gives an integer `N` in the ideal, which contradicts
  divisibility by `u > |N|`.
* Pairwise differences are therefore nonconstant.

### 2.2 §3 Proposition 3.1, Lemmas 3.2–3.3 (l.310–493): verified

* **Lemma 3.2** (l.329–356). The tent product has mass `u^l` and Lipschitz
  norm `O(l/u)`. The torus character criterion gives `|a|_∞ ≤ L` and
  `‖a·α‖ ≤ LR^{−j}`.
  * Induction step: `q = |a_i| t ≤ L√R ≤ R` needs `R ≥ L²`, which is
    absorbed in `A_j(l)`.
  * The error at coordinate `i` is `≤ (l−1)L^j · u/(4lL^j) + L^j R^{−j/2}`.
  * The recursion `A_j(l) = (2l)^{C'_j}(1+A_j(l−1))` gives `(C_j l)^{C_j l}`.
  * Checked.
* **Lemma 3.3** (l.358–422). This is a degree-by-degree Diophantine
  flattening, then lifting through the abelianization and descending to
  `[G,G]`.
  * Error bookkeeping: `qL/U ≤ U^{−1/2+o(1)}`, and the top-term error is
    `uL^j = U^{−1/(6A)}`.
  * Right-invariance removes `ε` at cost `E_1·|e|`.
  * With `A ≤ (CE_0)^{CE_0} ≤ E_1`, the thresholds are `E_2`.
  * Checked.
* **Proof of Prop. 3.1** (l.424–493):
  * Lattice-point count `≍ T^v`, and Schwartz–Zippel gives `O(T^{v−1})` zeros
    of `P`.
  * Generalized von Neumann for **vector-valued** pair-surjective projections:
    Cauchy–Schwarz along `ker π_j`. Pair surjectivity makes `π_i|_{ker π_j}`
    onto, so the increments `π_i h_l` are independent and uniform. Checked.
  * Telescoping gives `‖f‖_{U^{k−1}} ≫ δ^k`.
  * Base-`B` encoding with `B = 5T > 4T`: two-face equations hold digitwise
    and lift (`p > 4T`), so cube counts agree exactly. Checked; this is also a
    good Lean target, now **formalized** (`LinearRecurrence.encode_face_iff`, `modp_face_lift`).
  * The increment `α ↦ α + κ/4` is valid: the weighted sum of positive parts
    is `≥ 7κ/20`.
  * Regridding preserves `V` because `V` contains the diagonal.
  * `≤ 4/κ+1` rounds, `log T ≥ σ^{−(4/κ+1)}·(…)`, hence `T ≥ E_3`. Checked.

### 2.3 §4 Theorem 4.2 and (4.4) (l.496–631): verified

* The diagonal and pair conditions pass to `V_r` via pure tensors with one
  factor `(e,0)`-type, which is correct.
* Spanning identity (4.3). For Lie words with `r` non-diagonal inputs, the
  induced map `E^{⊗r} → 𝔨` is the same at every position, so it lies in
  `𝒜_r`. The reverse inclusion is by definition. Words of length `> s`
  vanish. Checked.
* The generic-solution polynomial (product of block determinants) is nonzero
  on `V_*`. Surjectivity of the parameter map onto `𝔴` is plain linear
  algebra. Checked.
* Qualitative equidistribution with `√2·n` coordinates: every nonzero
  horizontal character composed with the rational surjection has a nonzero
  rational coefficient times `√2`. Checked.
* Probability step: `E M ≥ 3δ/4` gives `P(M ≥ δ/2) ≥ δ/4`, hence density
  `≥ δ/4`. Then `λ = (δ/4)^{k+1}T^{−Dk}`. Checked. `λ` depends only on
  `(V, s, δ)`.
* (4.4): the diagonal comes from `y_*` and the rational-span argument. Pair
  surjectivity follows from algebraic independence of `x` and `x+R(y)` with
  `R` nonconstant. Checked.

### 2.4 §5 Theorem 5.1, two-base factorization (l.634–775): verified

* The grading `(a, 1_{b>0})` is a semigroup grading (add, max), and the
  bracket respects the filtration `C_{ab} ∈ 𝔤_{a+b}`.
* Restriction step:
  * `log h' ∈ 𝔲 ∩ ker ℓ`: BCH terms lie in `[𝔲,𝔲] ⊆ ker ℓ`, and
    `ℓ(−D + log h − C_0) = 0`.
  * `𝔲 ∩ ker ℓ` is a graded subalgebra because `ℓ` is supported on one
    component.
  * For `b>0`, `(L')^b ≤ L^{1/(2d)} ≤ L^{1/d}`.
  * Checked.
* There are `≤ dim 𝔭 = O_s(B)` restrictions. The cost tower
  `R ↦ R^{B^C}` after `O(B)` steps is `(Bp)^{B^{B^{C'}}}`, which equals
  `(Bp)^{G_B}`. Checked.

### 2.5 §6 Lemma 6.1, lattices, equidistribution, completion (l.778–956): verified

* Lemma 6.1:
  * The coefficient span equals `A^k V` with `A : e_b ↦ p^{−b}C_b`, using the
    substitution `x ↦ pV'`.
  * Vanishing at `(V',𝐲) = (0,𝐲_*)` forces a positive-degree monomial.
  * Coefficients of a pointwise bracket are sums of brackets of coefficient
    vectors, so `ℓ` kills `[𝔲,𝔲]`.
  * In the fallback case (all `(a,1)` generators killed), `ℓ` is supported on
    `(a,0)`.
  * Checked.
* (6.2) and the period `q`: the denominators of `Ad(c_X^{−1})` and of
  `log(c_X^{−1}ρ)` are controlled. Checked.
* Freezing: `d(ε(X,Z_j), ε(X_0,0)) ≤ R^+/D`. Right-invariance cancels the
  unbounded right factor `c_{X_0}`, and `ψ` is well defined on `K/Λ` by
  (6.2). Checked.
* Inverse substitution (l.902–917): translation by `X_0` and `𝐛` costs at most
  the scale to the lost power, and `pq ≤ L^{1/d}` gives the factor
  `L^{−i−|ν|/d}`. Checked.
* Completion: the single marginal is Haar on `K/Λ`; a proportion `≥ ξ/4` of
  boxes has mean `≥ ξ/4`; Theorem 4.2 then gives
  `ξλ/4 − λ_0/5 ≥ λ_0` with `λ_0 = ξλ/100`. Checked.

### 2.6 §7 Lemma 7.1 (l.959–1087) and §8 iteration (l.1089–1180): verified

* Lemma 7.1: KKL application as in §1.1. Then the replacement
  `cP^{l−1}[±T^l] → cW_0[R]` by classes mod `P^{d−l}` with Jensen, at
  remainder cost `O(ρ)`. Then the partition into cells and cube counting.
  Checked.
  * **Finding T-3 (minor, l.1065–1080).** When the fixed direction constant
    `c ≠ ±1`, the cube sum over increments in `cℤ` must be compared with the
    interval `U^a` norm. This needs the standard observation
    `Σ_{x,h∈(cℤ)^a} = Σ_{r mod c} (cube sum of u·1_{r+cℤ})` together with
    `‖u·1_{r+cℤ}‖_{U^a} ≤ ‖u‖_{U^a}` for `a ≥ 2` (linear phases are
    invariant). This is implicit in "≪_Q" and should be stated.
* §8:
  * Energy: `E(f−b)² ≤ α−α²` gives `E fb ≥ α²/2`.
  * Good cells have proportion `≥ δ²/4`.
  * Collisions are `O(1/T)`. `y ∈ ℕ^m` holds because `A` has positive entries
    and `t ≥ 1`.
  * Telescoping, clipping, and an energy drop `≥ δ²τ³/4` per round.
  * Size checks: one product nilmanifold per lineage, so `B ≤ E_3` and
    `G_B ≤ E_4`.
  * Scale recursion: `u' ≤ 2Gu` and `v' ≥ v/G − Gu` give
    `G^i v_i ≥ log N − G log B Σ_{j<i}(2G²)^j`. The paper writes `G²` in
    place of `G`, which is weaker and still valid. The sufficient condition
    `log N ≥ (4G)^{3J+3} log B` was rechecked and is **formalized**
    (`Iteration.scale_recursion`, `threshold_le_E4`, `all_rounds_performable`).
  * Tower: `J ≤ E_3` and `log G ≤ E_3` give `(4G)^{3J+3}log B ≤ E_4`, so
    `N ≥ E_5`, i.e. `δ ≤ 2exp(−(log^{(5)}N)^{1/C})`. Checked.
  * **Finding T-4 (cosmetic, l.1139).** `J = ⌈8/(δ²τ³)⌉` is conservative; the
    initial energy is `≤ 1/4`.

**Verdict `templates.tex`: MINOR CLARIFICATIONS** (T-1 LSS reduction; KKL v3
pin; T-3; T-4 cosmetic). No step was found that fails. The argument is long and
dense: a referee-level check of every `R^+` constant in §§5–6 would still be
valuable, but each constant dependency I traced was consistent.

---

## 3. `polarized.tex`

### 3.1 §2 Lemma 2.1 (l.248–313) and Corollary 2.2 (l.315–339): verified

Lemma 2.1 is proved by induction on `D`, grouping by leading coefficient.

* The chain `m ≤ Σ(n_a − (M_a−q)) ≤ n − (M−q) ≤ q+1` was checked, including
  the case where the group `g` with `M_g = M` is absent (it then removes
  `n_g ≥ M−q+1`).
* The confluent Vandermonde independence of the `(U+a)^r` on the top `m`
  coefficients was checked.
* The passage from weight `D` to all `d > D` was checked.

Corollary 2.2: the product-of-functionals argument uses the ideal condition
`R_j ∈ (U_1⋯U_h)ℚ[U]` essentially, which is correct. Sharpness comes from the
`t`-th difference.

### 3.2 §8 gap theorem (l.1108–1335): the algebra is verified

* **Signed table (l.1120–1165): exactly verified by computer.**
  `scripts/audit/signed_table.py` uses an exact rational polynomial library
  with no dependencies and checks:
  * `[Y^7]q^j = 0` for `j = 1,2,3` on all three rows.
  * Row values `[Y^7]q^4 = 4, 16, 4`.
  * `L([Y^7]q^4) = 19 − 52 + 34 = 1 ≠ 0`.
  * The total-degree-7 part of `Σ_rows w·B(q(Y),q(Y'))` is identically 0.
  * The partition weights `(19, −39, 21)`.
  * Both folded laws are equal, `(0,6,−5)`.

  The script also shows that the other total degrees (4–6, 8–24) do **not**
  cancel, so the `[u^4 v^7]` interpolation in l.1144–1146 is genuinely
  needed. The same identities are **formalized** in
  `PolySzemeredi/PolarizedCounterexample.lean`:
  * `eq_low` and `coeff_seven_q0_sq/cube` (symbolic in `b,c,d`);
  * `eq_lower`;
  * `eq_contrast_B` and `eq_contrast_four` (`= 1`);
  * `partition_weights`;
  * `bRow_one_two` (row values `78, 318, 78`, so each row alone is nonzero);
  * `coeff_eq_sum_eval` (coefficient extraction as a fixed signed sum of
    evaluations).

  The folded-law argument of l.1160–1163 is replaced by a direct coefficient
  computation.
* **Lemma 8.1 (Walsh lemma, l.1177–1266): verified by hand.**
  * Expectations are `≍ 1/24`.
  * Second moment: the overlap terms `M^{5}p^7 = M^{−1/4}` and
    `M^4p^6 = M^{−1/2}`.
  * Forbidden sums: `|E|J^3M^{−1/4} = o(1)`.
  * At least 7 blocks: `M J^6 (1−c)^{J−6} = o(1)` for `C` large.
  * Zero-sum incidence rank: `Σ 2^{4r}M^{3r−1}(Jp)^{4r} = O(J^{32}/M)`.
  * The five-mixed-representations bound `J^{35}M^{−1/4}`.
  * The final deletion argument (at most two representations inside `D`, at
    most four mixed).
  * All correct.
* **(8.4) `Σ_a c_a B(P̃_a(z),P̃_a(z')) = 0`: verified.**
  * Characters with `σ ∉ E` die on averaging over `z`.
  * `σ ∈ E` with `≤ 3` new powers forces `σ = 0` (Lemma 8.1).
  * `h ∉ 4S`.
  * No new powers: (8.2)–(8.3).
* **`A_i ≤ 3`: verified.**
  * Decimal digits with `d_s ≥ 100` and low part `≤ 24` (resp. `≤ 30` at
    degree 5) leave only the claimed monomial.
  * Walsh orthogonality on `4S = H∖{h}` gives `b = cχ_h`.
  * Then `[Y^7]` with (8.1) gives `c·2^n·L([Y^7]q^4) = 0`.
* **`Π_i ≤ 4` via `5S = H`: verified.**
* **Cubic relation (`A_i ≥ 3`) and quartic polarized relation
  (`Π_i ≥ 4`): verified.**

### 3.3 IMPORTANT: the counterexample is NOT explicit

The task description refers to "the explicit finite rational polynomial
progression counterexample … (via exact rational linear algebra)". **No such
explicit object exists in `polarized.tex`.** Theorem 1.4 (l.202–212) is an
*existence* statement, and the progression of l.1270–1278 is indexed by
`H = E ⊕ 𝔽_2^n`:

* `E = 𝔽_2^e` must carry the signed table with integer weights. After
  clearing the Lagrange-interpolation denominators of the `[u^4 v^7]`
  extraction, the table has 375 nonzero entries, common denominator `≈ 2^63`
  and total integer mass `≈ 2^{86.3}` (`scripts/audit/table_mass_and_lemmaT.py`).
  So **`e ≥ 87`**.
* `n` must be "sufficiently large" for the probabilistic Lemma 8.1. That needs
  `J^{35}M^{−1/4} = o(1)` with `J = ⌈C log M⌉` and an unspecified absolute `C`.
  The number of positions is `|H| = 2^{e+n}`, far beyond any explicit
  computation.
* The set `S ⊂ H` is chosen at random, not constructed.

This is not an error in the paper. The paper only claims existence. But it
means the gap example **cannot** be formalized as a finite matrix computation.
A full formalization would need:

1. the probabilistic Lemma 8.1 (second-moment and union bounds over `2^{e+n}`
   points);
2. the Fourier/decimal-digit arguments over an abstract `𝔽_2`-space;
3. the signed table.

Item 3 is **formalized** (Phase 2A). Items 1–2 remain open, so `thm:gap` itself is **not** formalized.
Separately, the identities `T_i = HK_i = Π_i` (Theorem 1.2, §§3–7) rest on
external analytic theorems: Green–Tao, Peluse Prop. 2.2, Kuca's arithmetic
regularity Lemma 2.13, Kuca Thm 1.4, and Host–Kra. These were read but not
re-derived.

**Verdict `polarized.tex`: MINOR CLARIFICATIONS.** Suggested edits:

* (i) State the size of the example (`|E| ≥ 2^{87}`) and that it is
  non-constructive.
* (ii) Flag in Theorem 1.4 that `T_i = HK_i = 4` depends on Theorem 1.2,
  whose upper bound uses the cited analytic results.

---

## 4. `gaps.tex`

* **Lemma 2.1 (l.153–188): verified.** The `h = 2` case is **formalized** in
  `PolySzemeredi/GapsStepTwo.lean`, together with `s_2 ≤ max(A, ⌊(3A−1)/2⌋)`.
  * It is stated for shifts `Q_j ∈ ℚ[X]` with `Q_j(0) = 0`; neither
    distinctness nor integrality is needed for this direction.
  * The ideal membership is recorded through `p(v) = B(1,v)`:
    `v^{D−A} ∣ p`, `(v−1)^{D−A+1} ∣ p` and `deg p ≤ A`.
  * Setting `Y_2 = 0` (resp. `Y_1 = 0`) bounds the `U_1`-degree (resp.
    `U_2`-degree) by `s`.
  * Setting `z_2 = z_1` kills `B(1,1)`.
  * The integration trick: `∂_{X_2}^{r−1}`, then `∂_{X_2}` and `∂_{Y_2}`, then
    `z_2 = z_1`, then antiderivatives `F_j` with zero gradient, give a scalar
    relation, so `(∂_v^r B)(1,1) = 0` for `r ≤ D−s`.
* **Degree count (l.190–200): verified.**
  * `3(D−A)+1 ≤ D` gives `s_2 ≤ ⌊(3A−1)/2⌋`.
  * For general `h`: `hd + C(h,2)(d+1) ≤ D` gives (1.3).
  * The telescoping product is `3h/(h+2)`.
* **Lemma 3.1 (l.214–282):** the existence claim was confirmed by exact linear
  algebra for `(m,E) = (4,12), (5,15), (4,13)`. The parity/interpolation proof
  was read and is correct.
* **Lemma 4.1 and §5 (l.285–453): verified at the level of exponent
  bookkeeping.**
  * Base-`R` digits modulo `K` force the full block.
  * Detector identity (5.1).
  * Full-support monomials through degree `L < 2m` have mean `z_j`.
  * The `−1/m!` discrepancy is cancelled exactly by the second family via
    inclusion–exclusion.
  * The exceptional row cannot merge, because the detector outputs differ.

**Verdict `gaps.tex`: SOLID.**

---

## 5. Consequences for the Lean plan (honest scope)

1. **Mathlib v4.28.0 has no nilmanifolds, Mal'cev bases, nilsequences,
   complexity of nilmanifolds, right-invariant Mal'cev metrics, or Gowers
   norms.** `grep` over `.lake/packages/mathlib` finds 0 hits for each.
   * LSS Thm 1.2 and Leng Thm 4 are statements *about* these objects. They
     cannot be packaged *faithfully* as hypothesis structures without first
     building that library.
   * An unfaithful structure is dangerous: it may be unsatisfiable, which would
     make every theorem that assumes it vacuous.
   * **Done:** `Interfaces.lean` contains a faithful KKL Thm 1.6 interface
     (`KKLTheorem16`); its statement is elementary. For LSS and Leng it records
     the citation and explains why no Lean structure is provided, rather than
     containing a fake one. No Lean theorem depends on LSS or Leng.
2. Theorem 1.1 of `templates.tex` (`quantitative_polynomial_szemeredi`) is
   **not** formalized. Its novel steps (Thm 4.2, Thm 5.1, Lemma 6.1 at group
   level, Lemma 7.1) are statements about nilmanifolds and Haar measure on
   `W/(W∩Λ^k)`. **Done:** the algebraic, combinatorial and bookkeeping
   components are formalized unconditionally. `FORMALIZATION.md` gives the
   exact map from paper steps to Lean declarations and lists everything that
   is not formalized.
3. The `polarized.tex` gap example is non-explicit (§3.3). Phase 2A (**done**,
   release passes) formalizes, with zero interfaces:
   * the exact signed-table identities;
   * the sharp step-2 ideal bound of `gaps.tex` (Lemma 2.1 for `h = 2`) and
     `s_2 ≤ max(A, ⌊(3A−1)/2⌋)`.

---

## 6. Lean status (after Phases 2A and 2B)

`LEAN_NUM_THREADS=4 bash scripts/release.sh` passes.

* There is no `sorry`, `admit` or `axiom`.
* `Checks.lean` prints axioms for 51 declarations. All use only `propext`,
  `Classical.choice` and `Quot.sound`.

Summary (details in `FORMALIZATION.md`):

* **Formalized, zero interfaces:**
  * `gaps.tex` Lemma 2.1 (`h = 2`) and `s₂ ≤ max(A, ⌊(3A−1)/2⌋)`;
  * the complete explicit signed table of `polarized.tex` §8.
* **Formalized components of `templates.tex`:**
  * §3: digits, encoding, mod-`p` lifting, increment pigeonhole and count,
    regridding, the Lemma 3.2 step and exponent recursion;
  * §4: `(ourV)` diagonal and pair surjectivity, and the counting in Thm 4.2;
  * §§5–6: restriction algebra, scales, right-invariant cancellation;
  * §§7–8: KKL parameter check (via `KKLTheorem16`), energy iteration, scale
    recursion, and the `E_5` closure.
* **Not formalized:**
  * `templates.tex` Theorem 1.1 and every statement about
    nilmanifolds/nilsequences;
  * `polarized.tex` `thm:gap`;
  * `gaps.tex` sufficiency and `h > 2`;
  * BCH.

**New observation made during formalization** (consistent with the paper, no
new finding). The diagonal claim for `(ourV)` (`templates.tex` l.618–621)
genuinely needs the common zero `y_*`. Without it, `k = 2`, `Q₀ = 0`,
`Q₁ = 1`, `P₀(t) = t² + t`, `P₁(t) = −t² + t` gives a functional that kills
`(ourV)` but not the diagonal. The paper does use `y_*`, which comes from
joint intersectivity (l.196–200), so this is not an error.
