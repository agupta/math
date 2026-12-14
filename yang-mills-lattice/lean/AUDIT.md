# Hostile audit of the `yang-mills-lattice` manuscripts

Branch `lean/yang-mills`, directory `yang-mills-lattice/lean/`.
Line numbers refer to the `.tex` sources in `../papers/` at commit `7dc33a4`.

**Scope.** None of the five manuscripts proves or claims the Yang–Mills mass gap. They
claim structural, gauge-fixing, conditional-independence, weak-coupling no-go and
transfer-spectrum theorems for 4D lattice Wilson gauge theory (mostly `SU(2)`). This audit
checks whether the proofs establish what is stated, records every gap found with line
numbers, and lists what has been machine-checked in Lean (see the final section).

Verdict scale: `SOLID` (proof is correct as written up to routine expository detail),
`MINOR FIXES` (correct statement, but at least one step needs a repair that I can see how to
do), `FATAL GAP` (a step fails, or I cannot see how to repair it, and the stated theorem is
not established).

| § | Manuscript | Verdict | Load-bearing open items |
|---|---|---|---|
| 1 | `NeutralMode.tex` | `SOLID` | none (expository N1–N7) |
| 2 | `PlaneEntropy.tex` | `MINOR FIXES` | P1 entropy-rate calculus, P3 local transport lemma |
| 3 | `CoulombCubes.tex` | `MINOR FIXES` | C1 discrete CLMS, C2 diagonal reflection, C3 gluing |
| 4 | `GaussianBridge.tex` | `MINOR FIXES` (conditional on §2, §3) | G1 [CC] Thm 1.4 at noise variance `2/β` |
| 5 | `WindingTransfer.tex` | `MINOR FIXES` | W1 OS foundations, W3 opposite-edge Lemma 6.1 |

No manuscript has a `FATAL GAP`. Nothing here bears on the Yang–Mills mass gap, and none
of the papers claims it.

---

## 1. `NeutralMode.tex` — exponentially small neutral transfer gap near the fundamental action

**Verdict: `SOLID`** (with expository items N1–N7 below; none affects a statement).

### 1.1 Statements checked

* **Thm 1.1 (`thm:smallgap`, l.119–154).** `n → ∞` through even integers, `β_n → ∞`,
  `log β_n = o(n)`. For (a) `σ = ρ` and (b) `σ = fundamental` there are faithful finite-dim
  unitary `ρ = ρ_n` such that for large `n`: `0 < E_sc ≤ exp(-c n³)` (l.130), with
  constants independent of `n`: (i) `‖w_ρ − w‖_∞ ≤ C/β`,
  `‖w_ρ − w‖_{C^{1,α}} ≤ C_α β^{-(1-α)/2}`, `‖Hess w_ρ‖_∞ ≤ C`, `cθ² ≤ 1 − w_ρ ≤ Cθ²`;
  (ii) Gaussian plaquette-angle tails on scale `β^{-1/2}`; (iii) charged bound
  `‖S|_{∩_{v∈A} ker P_v}‖ ≤ (1 − c/β)^{|A|}` for pairwise non-adjacent `A`.
* **Thm 1.2 (`thm:jets`, l.182–197)** and **Cor 1.3 (`cor:diag`, l.227–249)**: isotropic
  real-analytic weights `B_n > 0` with all character coefficients `μ_j(B) > 0`, matching
  the fundamental action to Taylor order `2k` at the identity and in the weighted
  character norm (l.190–191), retaining the slow mode.
* **Thm 2.1 (`thm:gaussian`, l.295–310)** — the tensor estimate. `X` compact metric with
  finite measure, `H ≥ 0` pointwise and PSD, `K = H ∏_{j≤m} k(x_j(u), x_j(v))`,
  `k(x,y) = exp(−|x−y|²/2)`; `f_j : ℝ^D → [−1,1]` `L`-Lipschitz with empirical mean
  `≥ η` on `A` and `≤ −η` on `B`. Then
  `|⟨F,KG⟩| ≤ e^{−am} ⟨|F|,K|F|⟩^{1/2} ⟨|G|,K|G|⟩^{1/2}` with `a = a(D,L,η) > 0`.
* **Lemma 2.2 (`lem:approx`, l.329–373)**, Lemma 4.1 (`lem:pivot`), Lemma 4.2
  (`lem:pattern`), Prop 4.3 (`prop:bad`), Lemma 5.1 (`lem:clusters`), Lemma 6.1
  (`lem:jump`), Lemma 6.2 (`lem:coarse`), Lemmas 8.1–8.2 (`lem:bump`, `lem:moment`).

### 1.2 Line-by-line verification (all re-derived)

* **Thm 2.1.** Verified completely.
  * `⟨φ_x,φ_y⟩ = k(x,y)` with `c_D² = (2/π)^{D/2}`; `k_* ⪯ 2^{D/2} k` (l.323–326): ratio of
    Gaussian Fourier densities is `2^{D/2} e^{−|ξ|²/2} ≤ 2^{D/2}`.
  * Lemma 2.2: weighted-`C_0` density of Gaussian translates (entire-function/Fourier
    uniqueness argument l.340–350 is correct with `δ = 1/2`, exponent
    `e^{−|t|²/2} e^{2t·b}`); precompactness of `t ↦ f(z+t)φ_0(t)` uniformly in `f`
    (Arzelà–Ascoli on the one-point compactification) gives `B_0 = B_0(D,L,ε)`
    independent of `f`; the error after pairing with `φ_x` is
    `C_D ε' e^{−|x−y|²/3} ≤ C_D ε' k_*(x,y)` (Gaussian convolution:
    `∫ e^{−|z−x|²} e^{−|z−y|²/2} dz = (2π/3)^{D/2} e^{−|x−y|²/3}`).
  * (2.4) `tilt`: with `b_j ∈ [−1,1]`, `Σ_j b_j ≥ ηm` on `A×A`, `s ≤ 1/(2B_0)`, each
    `1 − s b_j ≥ 0` and `∏_{j∉R}(1 − s b_j) ≤ exp(−sηm + s|R|)`. The error kernel
    `H ∏_{j∉R} k_j ∏_{j∈R} k_{*,j} ⪯ 2^{D|R|/2} K` by Schur's product theorem
    (`(A_i ⪰ B_i ⪰ 0) ⇒ ∘A_i ⪰ ∘B_i`). Summation gives
    `e^{−sηm}(1 + 2^{D/2} s ε e^s)^m ≤ e^{−sηm/2}` because `2^{D/2} ε e ≤ η/2`, `s ≤ 1`.
  * `(1 − s x)^{−1} ≤ (1 − s²B_0²)^{−1}(1 + s x)` for `|x| ≤ B_0`
    (⇔ `1 − s²B_0² ≤ 1 − s²x²`), tensorised over commuting factors.
  * Cauchy–Schwarz for the PSD form `⟨·, Q_− ·⟩` with `y = Q_−^{−1}Φ_G` gives
    `|⟨Φ_F,Φ_G⟩| ≤ e^{−sηm/2} (1 − s²B_0²)^{−m/2} ‖Φ_F‖‖Φ_G‖ ≤ e^{−sηm/4}‖Φ_F‖‖Φ_G‖`
    once `−log(1 − s²B_0²) ≤ sη/2`. So `a = sη/4` (l.426–428). **Machine-checked core:
    see §6.**
* **Transfer, §3.1 (l.474–519).** Time kernel PSD (exponential of a non-negative
  combination of positive-definite characters), Jentzsch/Perron–Frobenius for the
  strictly positive compact kernel, symmetry invariance of `Ω`, center twists commute
  with `S` (twisting both arguments of `𝒦`; `−1` central so `U_p` is invariant).
* **Charged bound, §3.2 (l.523–560).** `|Δ log f| ≤ Cβ` ⇒ `∫|∇ log f|² f ≤ Cβ`
  (integration by parts) ⇒ `‖f − f(·u)‖_1 ≤ C√β θ(u)` ⇒ common mass `≥ 1/2` for
  `θ(u) ≤ c/√β` ⇒ `‖v − π(u)v‖² ≤ 8(1 − ‖A_f v‖²)` (constant `8` re-derived:
  `½‖v−π(u)v‖² ≤ 2·(1−‖A_fv‖²) + 2·(1−‖A_fv‖²)`) ⇒ chaining `C√β` steps and Haar mean
  `E‖v − π(g)v‖² = 2` ⇒ `‖A_f‖ ≤ 1 − c/β`. The product structure over non-adjacent
  vertices and the reduction `ν|F| ≤ (1−c/β)^{|A|} S|F|` are correct.
* **Lemma 4.1 (pivot).** Layer-by-layer exposure gives independent Haar plaquette
  products; each active `(i,k)` plaquette is selected by `4` of the `2d` signed
  directions ⇒ average `2|B|/d`; cut losses `≤ 3V/n`; mixed-cube exchanges keep
  independence because replacement targets are edge-disjoint and their other three
  edges are unchanged pivots exposed first.
* **Lemma 4.2 (pattern).** Upper bound
  `log Z_{O,D,I} ≤ −(9/2)V log β + t|O| − (3/2) j ℓ + CV(1 + log ℓ + (log β)/n)`;
  lower bounds via spanning-tree gauge (`3V+1` free edges) and via active-torus trees with
  `(d−1)V + s` free active edges, `s ≤ V/n³`; identity `(3/2)(d−1) = b α_d` with
  `b = d(d−1)/2`, `α_d = 3/d`. All re-derived, including `u_p ≥ 1 − C/ℓ` on balls of radius
  `(pℓ)^{−1/2}` (Bernoulli).
* **Prop 4.3.** `#bad ≤ J + 2|I|` (l.613), the three full-pattern suppressions
  (`J + 2|I| ≥ V`, `|O|+|I| ≥ V/2`, `bV − |O| ≥ V/2`), `3^{bV}` patterns, chessboard.
  The choice order `K_0` (hence `ℓ`) first, then `n`, uses exactly `(log β_n)/n → 0`.
* **Lemma 5.1 (clusters).** *-connected separating boundary, Loomis–Whitney
  isoperimetry, Peierls sum with `φ(j)/L ≤ j`; all constants re-derived.
* **Lemma 6.1 (jump).** Edge-disjoint `12`-plaquettes (`≥ 1/27` per block since
  `⌊ℓ/2⌋ ≥ ℓ/3` for `ℓ ≥ 2`); fraction `≥ 1 − 27δ` ordered; empirical mean
  `≥ 1 − 54δ`; kinetic factor on four edges is exactly `k` in dimension `16` after scaling
  by `√b_0` (`w(uv^{−1}) = 1 − |u−v|²/2` for unit quaternions); Lipschitz constant
  `C/(r√b_0) ≤ C√(K_0/ℓ)`; residual kernel PSD and pointwise positive; chain of
  projected transfers with squared intermediate projections.
* **§7 tuning.** `P(F_0 ≠ F_{2a}) ≤ e^{−ca³}`; `(1 − 24δ)(1 − δ) > 1/2` at
  `δ = 10^{−3}`; `Cov(F_0,F_{2a}) ≥ v − ½ P(F_0 ≠ F_{2a})` (by stationarity the two
  one-sided disagreement probabilities are equal); conditioned tests lie in the scalar
  sector orthogonal to `Ω`, so `Cov ≤ v e^{−(a+1)E_sc}`; hence
  `E_sc ≤ C a^{−1} e^{−ca³}`. **Machine-checked (the indicator-covariance identity, the
  `δ = 10^{−3}` arithmetic, and the covariance ⇒ gap step): see §6.** The disagreement
  bound `e^{−ca³}` and the sector orthogonality are checked by hand only.
* **§8 (jets).** Moment limits `2^i (2i+1)!!` (Gamma(3/2, scale 4) moments) ⇒ uniformly
  invertible Hankel system; triangularity of `𝒟` on `z^l`
  (`𝒟 z^l = −l(2l+1) z^{l−1} + l(l+2) z^l/β`) gives the order-`(k+1)` zero and Taylor
  matching to order `2k+1`; positivity of `μ_j` via (8.7) and integration by parts
  `μ_j(F_{γβ})/(j+1)² = (2/(πγβ)) ∫_0^π e^{γβ(cos θ−1)} cos((j+1)θ) dθ`; the
  difference-of-PD-functions argument for (1.6).

### 1.3 Issues (none affects a stated theorem)

* **N1 (expository, l.119–131, l.1057–1062).** The constructed `ρ_n` is tuned *in finite
  volume* by an intermediate-value argument on an unknown ground-state probability; its
  dimension is `≍ 2^{2K_0 β_n}` and its Hessian at the identity is
  `1 + 2tp/β ≈ 1 + 2tK_0` times the fundamental one (l.1386–1388). The paper says so
  (l.82–83, l.251–261) — the theorem says nothing about any fixed action, and in
  particular nothing about the fundamental Wilson action. Readers must not over-read
  l.62–64 (`C^{1,α}` closeness) as closeness in `C²`.
* **N2 (constant bookkeeping, l.437–440, l.768–790, l.997–1001).** All "constants
  independent of `n`" depend on the fixed `K_0`, and `c` in `e^{−cn³}` depends on `K_0`
  and on the block size `L`; the order of choices is `δ → q → K_0 → q_1 → L → n`. This is
  consistent but only implicit; the hypothesis `log β_n = o(n)` is used exactly in Prop
  4.3 (l.786) and in the tail bound (l.804).
* **N3 (expository, l.646–652).** "Greedy selection retains a fixed fraction" — the
  conflict degree bound is correct (each target face has four edges, each in `O(1)`
  spatial cubes), but the resulting `κ` should be stated as `κ = 1/(2d·(1+Δ))` for an
  explicit conflict degree `Δ`.
* **N4 (expository, l.728–765).** The chessboard estimate mixes spatial *site*
  reflections (conditioning on the two fixed planes) with *half-integer* time
  reflections (PSD transfer `SP`). Both doubling inequalities are correct; the
  dissemination argument is the standard one (Fröhlich–Israel–Lieb–Simon) and is
  sketched only. Events must be measurable w.r.t. slices for the time reflections —
  this is stated (l.753).
* **N5 (expository, l.358–359).** Borel choice of the coefficients `a_b(z)`: fine
  (finite list, first index achieving the bound; the weighted sup norm can be taken over
  a countable dense set).
* **N6 (expository, l.1059–1061).** Continuity of `t ↦ E_t F_0` in the *infinite-time*
  law uses norm continuity of `t ↦ S_t` and an isolated simple top eigenvalue; correct
  but only asserted (l.514–519).
* **N7 (typo-level, l.1088).** From `v − ½e^{−ca³} ≤ v e^{−(a+1)E_sc}` one gets
  `(a+1)E_sc ≤ −log(1 − e^{−ca³}/(2v))`, i.e. `E_sc ≤ C (a+1)^{−1} e^{−ca³}`; the stated
  `C a^{−1} e^{−ca³}` is equivalent.

### 1.4 Lean targets

1. The **abstract tilt / Cauchy–Schwarz core of Thm 2.1**: for a real inner product space,
   a PSD self-adjoint `Q_−` with right inverse `R`, `⟨y,Ry⟩ ≤ κ⟨y,Q_+y⟩`, and the two
   tilted bounds (2.4), conclude `|⟨Φ,Ψ⟩| ≤ ρ√κ ‖Φ‖‖Ψ‖`. Plus the scalar/tensorised
   inverse bound and the exponent bookkeeping (`a = sη/4`).
2. The **finite-dimensional expansion step (2.4)**: matrix form of the subset expansion
   with Hadamard products, needing the Schur product theorem.
3. The **variational transfer-gap upper bound** of §7: covariance lower bound for
   indicators with equal means, the spectral upper bound on the orthogonal complement,
   and `E ≤ ε/(v k)`.
4. Elementary estimates from §3: `cos θ ≤ e^{−θ²/2}` on `[0,π/2]`,
   `1 − w^{2p+1} ≤ (2p+1)(1 − w)` on `[−1,1]`, `u_p ≤ e^{−pθ²}`.

---

## 2. `PlaneEntropy.tex` — conditional independence at an infinite slice; extremality

**Verdict: `MINOR FIXES`.** I found no false statement and no broken inequality. Several
load-bearing measure-theoretic steps are only asserted in a few lines, though (items
P1–P5). They need written proofs before the paper can be called complete. I can see how
to write each of them; none looks like it hides a counterexample. Everything else below
was re-derived.

### 2.1 Statements checked

* **Thm 1.1 (`th:coupling`, l.186–202).** For every translation-invariant Gibbs law `μ`
  (Wilson weight `exp{u(χ_ρ + χ̄_ρ)}`, `u > 0`, compact matrix group, faithful `ρ`; or
  finite spins with invertible strictly positive symmetric bond matrices): the closed
  half-spaces `𝒜, ℬ` are conditionally independent given the slice `Z`; `μ` is the unique
  parallel-stationary coupling of its half-space marginals with `d_m(η) = 0` for all `m`;
  quantitatively `|E_η A − E_μ A| ≤ ε + C√d_m(η)` (l.194–197); `μ` is reflection
  invariant and determined among translation-invariant Gibbs laws by the law of `Z`.
* **Thm 1.2 (`th:zero`, l.249–264).** For finite-valued `F`:
  `h_∥(F|𝒜) = 0 ⟺ F is 𝒜-measurable`, with the quantitative prediction bound (l.257–261).
* **Thm 1.3 (`th:power`, l.271–281).** `I_μ(U_J ; ℛ_k | 𝒜) ≤ C k^{−a}`, uniformly over
  translation-invariant Gibbs laws; `a = 1/2` for finite spins.
* **Thm 1.4 (`th:patch`, l.293–312)** and **Thm 1.5 (`th:turn`, l.323–341)**:
  `⋂_k(𝒜 ∨ ℛ_k) = 𝒜`; the full tail equals the invariant field of every nonzero translation
  (every nonzero vector of `2ℤ^d` for spins); translation-ergodic ⇒ extremal among all
  Gibbs laws.

### 2.2 Re-derived and correct

* **(2.2)–(2.3) `costloss` (l.515–528).** From Lemma 2.1, the slab entropy increments of a
  stationary Gibbs law are all equal to `P − Eφ`, so `d_m(μ) = 0`; since a coupling keeps
  the endpoint and half-space marginals, `L_{2m}(η) = L_{2m}(μ) + d_m(η) − d_m(μ) = d_m(η)`.
  The reflected-copy version (l.524–528) gives `L_{2m} = 2 L_m^{(+)}(μ) = 0`.
* **Lemma 2.1 (`lem:loss`).** The equality argument: a non-increasing sequence of increments
  whose Cesàro means converge to `P − Eφ` and whose first term is `≤ P − Eφ` is constant.
  **Machine-checked: see §6.**
* **(2.4) `replace` (l.537–565).** Gibbs variational identity
  `H(ν) + E_ν φ_S = log Z_S − D(ν‖γ_S)` per cell, subadditivity for the old law, exact
  product for the new law, `L_m(λ') ≥ 0` ⇒ `gain ≤ r^p L_m(λ)`, then Pinsker. Constant
  `c ∝ r^{p/2}` (used again at l.1475).
* **Lemma 3.1 (`lem:move`).** Range of `K_I` on polynomials: the Fourier coefficient of
  `w = Σ_m (u^m/m!) χ_{(ρ⊕ρ̄)^{⊗m}}` at an irrep `π` is
  `Σ_m (u^m/m!) mult_m(π)/d_π > 0` for every `π` occurring in some tensor power (faithful
  `ρ`). The identity `SD − C'S = S·e` with `C' = M C'' M^{−1}`; the telescoping of path
  errors keeps only the *original* multipliers as prefactors (so the possibly large
  `C'` never multiplies an error).
* **(3.3) collapse (l.716–726)** by direct integration of `X_0` against
  `S(X_{−1},X_0) S(X_0,X_1)`; **(3.5) `root`** (l.798–808) by disintegration; the
  formula `E a_C^+ = ∫⟨√p_x, C√p_x⟩ dμ_out`.
* **Thm 1.2.** `d_m(η) ≤ b` via data processing and `I(𝒱;𝒜|Z) = 0`;
  `E_η Bθ B − E_μ BθB = ‖E[B|𝒜,𝒰] − E[B|𝒜]‖²`.
* **Lemma 5.1 (`costplanes`).** All three contributions are `O(m/ℓ)`. The telescoping
  `R[e(ℓ−m) − e(ℓ)] ≤ e(ℓ − Rm) − e(ℓ) ≤ e(1) ≤ C` with `R = ⌊(ℓ−1)/m⌋ ≥ ℓ/(2m)` for
  `ℓ ≥ 2m` uses monotonicity of `ℓ ↦ e(ℓ − m) − e(ℓ)`. That is
  `I(X_{1:m}; X_{≥ℓ} | X_{≤0}, Y)`, monotone in the distant cut. **Machine-checked: see §6.**
* **Lemma 5.2 (`costgain`)**: Pythagoras for each pattern; the shielded region; the factor
  `2` from "at least half the patterns".
* **§5.3 degree bounds**: `K_I^{−1}` on `𝒱_n(I)` has norm `≤ exp(C n log n)` since a
  constituent first appearing in degree `s` has eigenvalue `≥ u^s/(s! d_π)` and
  `d_π ≤ (2 dim ρ)^s`; Taylor truncation at order `n/D` gives `exp(−c n log n)`.
  Optimisation `n = ⌊b log k / log log k⌋` gives a power. **χ²-bound**
  `D_KL(p‖r) ≤ ∫ (p−r)²/r` (l.1303–1307) — **machine-checked (finite form): see §6.**
* **(1.10) additivity for two sides (l.1441–1444)**: via
  `I(J_+,J_−; Z | Z[k]) ≤ I(J_+; Z|Z[k]) + I(J_−; Z|Z[k])` (using `J_+ ⊥ J_− | Z`) and
  independence of the two halves given `Z`.
* **§6 positivity of `T`.** The Gaussian factorisation
  `w(g g'^{−1}) = ∫ L(g,z) L(g',z) dγ(z)` holds, because
  `⟨Φ(g),Φ(g')⟩ = 2u Re χ(g^{−1}g') = u(χ + χ̄)(g g'^{−1})`. The split identity
  `g_e g'^{−1}_e ∼ U_e h_j V_e^{−1} h_i^{−1}` (conjugation by `a_i`) checks. Enlargement
  leaves "entropy + energy" unchanged (the change in mean log weight is exactly
  `−h(D | step)`). Redrawing increases it, and projection with Gibbs' inequality
  `E_ν log q − D(ν‖γ) = −D(ν‖qγ) ≤ 0` increases it again. Zero loss then forces all
  equalities.
* **Thm 1.5.** `𝒯 ⊆ 𝒜` from `(1.12)`, in every translate and orientation. Then
  `E[B | ℋ_r^+] = (T^{r−j} f)(U_r)`, `T ≥ 0` gives `T^n → Π_{ker(1−T)}` strongly, and
  `g(U_{j+1}) = g(U_j)` a.s. for `g ∈ ker(1−T)`. Conversely `ℐ_v ⊆ 𝒯` by translating local
  approximants. `ℐ_{e_i} = 𝒯` for all `i` forces `ℐ_v = ℐ_{ℤ^d}`. Tail-trivial ⇒ extremal
  (Georgii, Thm 7.7).

### 2.3 Issues

* **P1 (needs a written proof, l.400–441).** The conditional-entropy-rate calculus is used
  for *continuous* variables, in the relative-entropy convention, conditioning on
  *entire* infinite fields. That covers the lexicographic formula, existence of the limit
  (possibly `−∞`), the chain rule for rates, and additivity for conditionally independent
  fields. It is asserted in about 20 lines. Standard ingredients exist (regular conditional
  laws on standard Borel spaces, monotone limits of relative entropy over increasing
  σ-fields), but every quantitative theorem depends on this calculus. It should be a
  lemma with a proof.
* **P2 (citation missing, l.455–468).** The variational principle (`h + Eφ ≤ P`, with
  equality for stationary Gibbs laws) for a bounded finite-range interaction on a compact
  spin space. It is standard (Georgii, *Gibbs Measures*, Ch. 15) but uncited; the paper
  re-derives only the equality direction.
* **P3 (needs a written proof, l.690–708).** The infinite-volume *local* version of Lemma
  3.1 ("tubes", fixed exterior, axial gauge only along finite strings). The finite-torus
  identities are clear, but the claim that every factor outside the tube commutes with
  each move needs an explicit support bookkeeping lemma, with a bound on the number of
  layers added per move.
* **P4 (needs a written proof, l.1188–1229).** Inductive coefficient and degree bounds in
  Lemma 5.3. With `q` fixed the constants `C_1 → C_3 → …` grow geometrically in the number
  of moves. That is harmless, but the truncation order `A` must be re-chosen at every move
  (it depends on the current `C_1`). The text reads as if one `A` serves all moves.
* **P5 (expository, l.1644–1648).** "Equality forces the specified product law
  conditionally" uses superadditivity of mean relative entropy against a conditional
  product on disjoint boxes, together with tiling. Correct, but it should be stated as a
  lemma, because it is the step that yields positivity of `T` for *every* stationary
  Wilson law.
* **P6 (scope note, l.334–340).** "Every translation-ergodic Gibbs law is extremal among
  all Gibbs laws" is a strong structural statement, false for general finite-range models.
  The proof uses the coordinate-slice Markov property (Thm 1.1), the quantitative
  exterior estimate (Thm 1.3), and positivity of `T` (Wilson) or of `T²` (spins). It is
  therefore restricted to the interactions specified at l.137–159: nearest-neighbour,
  invertible strictly positive transfer, faithful Wilson action. Readers should not extend
  it to other interactions.

### 2.4 Lean targets

1. Finite-alphabet information theory used throughout (Shannon form): non-negativity of
   KL via `log x ≤ x − 1`; **zero conditional entropy ⟺ a.s. functional dependence** (the
   finite core of `(1.4)`); the χ² upper bound for KL (l.1303–1307).
2. Lemma 2.1's Cesàro/monotonicity argument and Lemma 5.1's telescoping bound — both are
   self-contained real-sequence lemmas.
3. (Out of reach for now) entropy rates of random fields, Gibbs specifications, reverse
   martingales over infinite-volume σ-fields.

---

## 3. `CoulombCubes.tex` — center order, static charges, slice concentration, coercive gauges

**Verdict: `MINOR FIXES`.** No step is false. No constant called "absolute" secretly
depends on `n`, `N`, `b` or `β`, and no limits are exchanged invalidly. Every probabilistic
step is conditional on the invariant σ-field `𝓘` and closes with one union bound over
`e^{CT}` objects. The verdict reflects the logic, not the writing: six load-bearing analytic
steps (C1–C6) are dense sketches, and the paper cannot be called refereed until they are
written out. I see a repair for each.

### 3.1 Statements checked

* **Thm 1.1 Center order (l.163–172).** There is an absolute `c > 0` such that for `β`
  large and every integer `1 ≤ b ≤ e^{cβ}`, `inf_{μ∈𝓜_{β,b}} inf_{v∈ℤ³} E_μ P_b(0)P_b(v) > 0`.
  There also exist translation-invariant Gibbs laws with opposite nonzero `⟨P_b⟩`. The
  lower bound may depend on `β, b` (l.174). `𝓜_{β,b}` is the set of subsequential limits of
  periodic laws (l.150–155), *not* all Gibbs laws. The statement is therefore weaker than
  "every Gibbs law", and the paper is clear about this.
* **Thm 1.2 Static charges (l.206–222).** `βV^±_β(v) = 3(G₃(0) − G₃(v)) + o(1)` uniformly in
  `|v| ≤ e^{cβ}`, and `0 ≤ σ_β = o(β^{−1}e^{−cβ})`. Sanity check: `3(G₃(0) − G₃(v))/β` equals
  `g² C_F (G(0) − G(v))` with `g² = 4/β` and `C_F = 3/4`, which is the tree-level lattice
  Coulomb potential. The small ranges `e^{cβ}` do not conflict with asymptotic freedom,
  where `σ ≈ e^{−5.4β}`. The bound `σ_β = o(β^{−1}e^{−cβ})` is **not** a confinement or
  deconfinement claim; it is compatible with either.
* **Thm 1.3 Slice concentration (l.262–272).** For bounded gauge-invariant `g` of measured
  slice links, supported in `|y|,|z| ≤ w`, with Euclidean Lipschitz constant `D`:
  `E_* e^{λ(g − E_*g)} ≤ exp(Cλ²D²w/β)` a.s., for all `λ ∈ ℝ` and all `β > 0`, with `C`
  absolute.
* **Thm 1.4 Coercive gauges (l.312–348).** Assume `10 log β ≤ T ≤ c₀β`, window side
  `≤ e^T`, and compact extent `≤ b/10`. With conditional probability `≥ 1 − e^{−T}`,
  simultaneously for all boxes of aspect ratio `≤ 2`:
  1. the minimiser is unique and `max|1 − A_e| + [ψ_D]_BMO ≤ C√(T/β)`;
  2. `Q_A(u) ≥ ¼‖du‖²` and the SDP relaxation is tight with a rank-one solution;
  3. `g_p g_q^*` is a gauge-covariant `C`-Lipschitz contraction;
  4. `E_* 1_𝒜 |1 − A_e|² ≤ C/β`.
* **Thm 1.5 Straight lines (l.379–395).** For every `β > 0` and every translation-invariant
  Gibbs `μ` on `ℤ⁴`: `e^{−V^W_μ(R)} = ‖T_{μ,R}‖_op`, and the same `3(G₃(0) − G₃(Re))/β`
  asymptotics hold for `R ≤ e^{cβ}`.

### 3.2 Re-derived and correct

* **Excess identity (e:qa), l.299–305.** For unit `u`,
  `Q_A(u) = ½Σ a_e|u_y − u_x|² − ΣRe(u_x^* j_e u_y)` is the exact excess of `gu` over `g`.
  `Re(p^* j q)` is skew in `(p, q)` for imaginary `j`.
* **Lemma 4.2 Stability (l.1587–1608).** Add the two excesses (for `u` in problem `V` and
  `u^*` in problem `W`). Cyclicity of `Re` gives
  `Σ Re(g_x^*(V_e − W_e) g_y (1 − u_y u_x^*))`, and `|1 − u_y u_x^*| = |u_x − u_y|` for unit
  `u_x`. Cauchy–Schwarz then gives `½‖du‖² ≤ ‖V − W‖₂‖du‖₂`, so `‖du‖₂ ≤ 2‖V − W‖₂`.
  **Machine-checked (finite-graph form): see §6.**
* **Transition identity (e:transition), l.1799–1803**, and the **unit cutoff identity**
  `|d(ζu)_e|² = ζ_xζ_y|du_e|² + |dζ_e|²` (l.1857). **Machine-checked: see §6.**
* **Divergence-free pairing (l.1815–1818).** `Σ j_e(f_x + f_y)dv_e = Σ j_e(f_x v_y − f_y v_x)`
  by zero divergence applied to `d(fv)`.
* **Lemma 3.1 (l.993–1054).** `W^*W = S`, `Q(A)W = W M_Q`, the normal-ordering formula,
  `‖Φ‖ ≤ H`, Hölder, and `H ≤ e^{4CD²/β}` from (e:Gmgf) at `t = 1, 2`. **(e:mgf)
  (l.1056–1107):** the Lipschitz factor is `4ΣD_j²`, and `SP₀ ≥ e^{−2βN}S`, which is
  `o(J)`.
* **(e:smallball) (l.835–856):** `Σ_j E F_jF_j' ≥ E FF'/J` for a PSD form, then Markov with
  `‖Q‖² + ‖Q'‖² ≤ H²`. **(e:bad) (l.858–929):** `n = 3V + 1` free variables,
  `Z_{β/2} ≤ (Cβ^{−3/2})^{n−4}`, and the `e^{O(log β)}` residual is subextensive.
* **Lemma 7.1 (l.2686–2788)**, the **three-positions identity**
  `2Z₁ = (Z₁+Z₂) + (Z₁+Z₃) − (Z₂+Z₃)`, and the **face recursion (l.2989–2999)**
  `Re P − Re P_i = (Re B_i − 1)Re P_i − Im B_i·Im P_i` with `1 − Re B = |B − 1|²/2` for unit
  `B`. **Face recursion machine-checked: see §6.** Lemma 7.1 and the three-positions
  argument are checked by hand only.
* **First-failure induction (l.3034–3177).** Level exponents `α₀ = ¼ < α = ½`; `N' ≤ 2N/3`
  forces `τ` small. Markov gives `16C_τ/K²`, concentration gives `e^{−c_τK²T}`, and the union
  bound runs over `e^{CT}` objects. Constants are chosen in the order `δ → K → c₀`.
  `e^{−T/2} ≤ β^{−5} = o(s₀)` needs exactly `T ≥ 10 log β`, matching l.315.
* **§9 (l.3278–3534).** `1 − |R|² ≤ 2(1 − Re R) = av|1 − P|²` (l.3296–3298), and
  `Π|R_i|² ≥ 1 − Σ(1 − |R_i|²)`. Also checked: the adjoint identity
  `4(Re q)² = |q|² + Tr(PB(q))`, even-`b` positivity from the torus Markov property, and
  `|Tr(CX)| ≤ ‖C‖ Tr X`. **Word bounds machine-checked: see §6.**
* **Lemma 10.2 (l.3650–3720).** `Σ_a T_a ⊗ T̄_a` acts as `X ↦ Σ σ_a X σ_a`, with
  eigenvalue `3` on the singlet and `−1` on the adjoint.
* **Trial bound (l.3778–3926).** The dipole energy `‖dg⁰‖² = 2(G(0) − G(v))` gives
  `V⁺ ≤ 3(G(0) − G(v))/β`.
* **Slope (l.3958–3991).** Write `H = −log` correlation. `H` is concave (log-convexity
  from the transfer trace) and `H(0) ≥ 0`, so `H(R)/R` is non-increasing, and the secant
  bound holds for `R > R₀ > R₁`. With `R₀ = ⌊e^{cβ}⌋` and `R₁ = ⌊R₀/2⌋`, uniformity of
  (e:static) up to `e^{cβ}` gives `σ ≤ o(1/β)/(R₀ − R₁)`. The `sup`/`limsup` at `R₀` against
  `inf`/`liminf` at `R₁` is handled correctly (l.3984–3986). **Machine-checked (secant
  and monotone-ratio lemmas): see §6.**

### 3.3 Issues (none falsifies a stated theorem)

* **C1 (needs a written proof and a correct citation, l.1487–1573).** The discrete CLMS
  estimate (e:clms) carries every coercivity and transition bound in §§4–8, but its proof
  is a sketch: Stokes on interpolants, a cell-average stream `Ψ`, periodisation with a
  cutoff that absorbs `log(N/r)` (l.1536–1541), and a mismatch estimate (l.1559–1569).
  At l.1519–1520 the text attributes "the Coifman–Lions–Meyer–Semmes div-curl estimate"
  to `[LS, Theorem 3.1]`. `[LS]` (bibliography l.4549–4552) is Lenzmann–Schikorra, *Sharp
  commutator estimates via harmonic extensions*. The primary source is Coifman–Lions–
  Meyer–Semmes, J. Math. Pures Appl. 72 (1993), combined with Fefferman `H¹`–BMO duality.
  The discrete-to-continuum comparison should be a lemma with explicit constants.
* **C2 (needs a written proof, l.1111–1249).** The diagonal reflection is the only route to
  averaging in `y, z`, so Thm 1.3 rests on it. The geometry is correct: each crossing
  plaquette is an `xz`-square with opposite corners on the seam, the reflection swaps
  `q₁ ↔ q₂` with no link reversal, and the kernel `⟨v_{q₁}, v_{q₂}⟩` is positive. What is
  not shown is the skew-to-rectangular period switch and the disjointness of the packed
  `x`- and `z`-families (l.1155–1161, l.1211–1229).
* **C3 (needs a written proof, l.1940–2139).** Prop 5.2 (glue). The contraction
  (e:contract) in the Morrey-type norm `𝒩`, and the cube conventions in (e:pass)
  (l.2112–2131: reflected tiles, "no resizing"), are asserted in prose. The scalings are
  consistent with the decay in Lemma 5.1.
* **C4 (needs a written proof, l.4370–4375, l.4431–4433).** Lemma 11.2 (pass). The
  spectral-edge argument (l.4471) needs the temporal support `d` of `F̂` to be independent
  of the tolerance. The one-sentence justification ("each move enlarges the active set by
  a fixed number of layers") is believable because the number of moves `q` is fixed, but
  it must be proved. This is the same support-bookkeeping gap as **P3** in
  `PlaneEntropy`.
* **C5 (should be a standalone proposition, l.4007–4036).** The claim that *every*
  translation-invariant Gibbs law is reflection invariant is general and unexpected. The
  argument is `‖1 + s(C − C^*)‖ ≤ 1 + Cs²` plus the pressure bound, differentiated from both
  sides. It is correct as far as I can check, and Thm 1.5 depends on it.
* **C6 (needs a written proof, l.608–693, l.771–830).** The half-block approximation.
  Invertibility of `K_I` on polynomials (Funk–Hecke) is fine. Uniformity in the transverse
  box and the tube-product assertion are only sketched.
* **C7 (wrong citation of a constant, l.1598–1601).** Coercivity `Q_A ≥ ¼‖du‖²` does **not**
  follow from the regularity condition `a_e ≥ ½` at l.1580: that gives only
  `(¼ − CM)‖du‖²`. It needs `a_e ≥ 1 − CM`, which l.1584 supplies (`max|1 − A_e| ≤ CM`). The
  proof should cite l.1584.
* **C8 (should be stated explicitly, l.1622–1624).** The Lipschitz bound for `g_p g_q^*`
  uses `|u_p − u_q| ≤ C‖du‖₂` via the discrete embedding `ℓ^∞ ≤ ℓ⁶` together with (e:sob).
  This is false in the continuum, so it should be said.
* **C9 (expository, l.2269–2273).** Summing (e:totalpsi) over `CT` bands gives a factor
  `T`, not `T²`, only through almost-orthogonality. The text does state "the band supports
  have bounded overlap" (l.2271), which suffices. An explicit
  `‖Σψ_l‖² ≤ C Σ‖ψ_l‖²` would help the reader.
* **C10 (statement hygiene, l.319–320).** With positive-integer sides, "extent at most
  `b/10`" makes Thm 1.4 vacuous in the cylinder for `b < 10`. This is harmless because §9
  treats bounded `b` separately (l.3512–3523), but the statement should say so.
* **C11 (statement hygiene, l.262–272).** Thm 1.3 should say that the longitudinal extent
  on `ℤ⁴` is unrestricted (the proof allows it), and that "Euclidean Lipschitz" refers to
  the ambient `ℝ⁴` coordinates of the measured links.
* **C12 (order of limits, l.3744–3762).** Uniformity in `v` for (e:upper) needs an
  explicit diagonal choice: given `ε`, fix `R_ε` with `G₃ < ε` beyond it, then the cubes
  for `|v| ≤ R_ε`, then `β`. The text compresses this, but the order is valid.
* **C13 (order of constants, l.2917–2922).** The threshold on `δ, M` in Lemma 7.1 depends
  on `ε` through `λ`, and §8 fixes `ε` first. This is consistent, but it should be stated
  once.

### 3.4 Lean targets (finite, quaternion-algebraic)

1. Quaternion identities: the edge excess identity, the transition identity (e:transition),
   the unit cutoff identity, and the face recursion with `1 − Re B = |B − 1|²/2`.
2. **Stability on a finite graph (Lemma 4.2):**
   `excess_V(u) + excess_W(u^*) = Σ Re(g_x^*(V − W)g_y(1 − u_y u_x^*))`, hence
   `‖du‖₂ ≤ 2‖V − W‖₂` under ¼-coercivity. This is the slice Coulomb-gauge comparison
   inequality.
3. The word bounds of §9 and the RP small-ball algebra `Σ_j B(F_j,F_j) ≥ B(ΣF_j, ΣF_j)/J`.
4. Potential comparison: concave `H` with `H(0) ≥ 0` has non-increasing `H(R)/R`, and the
   secant bound behind `σ_β`.
5. (Later) the Dirichlet dipole energy on a finite graph, the spectrum `{3, −1, −1, −1}` of
   `Σ_a T_a ⊗ T̄_a`, and log-convexity of positive exponential sums.

---

## 4. `GaussianBridge.tex` — a 4D near-identity gauge from a Gaussian bridge

**Verdict: `MINOR FIXES`, conditional on [CC] and [PE].** The paper's own reasoning has no
fatal gap. I re-derived the exponent bookkeeping, the operator and numerical-radius
argument, the quaternion identities and the union bounds; all are correct. The verdict
is conditional in two ways:

* It depends on `PlaneEntropy` Thm 1.1 together with its §7.2 Gaussian factorisation, and
  on `CoulombCubes` Thms 1.3–1.4 together with their §§4–8. Both companions are audited
  above, and each is rated `MINOR FIXES`.
* It depends on one **unproved adaptation** of [CC], described in G1.

### 4.1 Statements checked

* **Thm 1.1 (l.176–196).** Fix absolute `C, c₀`. For `β` large, `10 log β ≤ T ≤ c₀β`,
  `1 ≤ L ≤ e^T` and `μ` any translation-invariant Gibbs law (l.155), the following holds
  with probability `≥ 1 − e^{−T}`. There is a gauge `G` on `[−L,L]⁴` with
  `max_e|1 − Q_e| + max_{i,B}[m_B(log Q_i) + m_B(Im Q_i)] ≤ C√(T/β)`. Here `m_B` is the
  `r^{−d/2}H^{−1}`-normalised local norm (l.162–166).
* **Thm 1.2 (l.238–257).** For `1 ≤ R ≤ e^{cβ}`, every real profile `b`, every `m ≥ 1` and
  every `s > 0`: `P(|Σ_{t<m}Σ_x b_x φ(Q_{x,t})| ≥ s) ≤ C e^{−cβs²/(m‖b‖²_{6/5})} + Cm e^{−cβ}`.
* **Thm 1.3 (l.280–297).** Coarse plaquette bound
  `P(|P − 1| ≥ s) ≤ C e^{−cβrs²/m} + Cm e^{−cβ}` for `4r ≤ e^{cβ}`, with a simultaneous
  version under the hypotheses of Thm 1.1.
* Supporting results:
  * Lemma 2.1, the skew test (l.320–337);
  * Lemma 4.1, one step under arbitrary symmetric endpoint weights (l.664–677);
  * Lemma 5.1, `‖K_m‖ ≤ C` uniformly (l.800–811);
  * Prop 6.1, temporal links (l.950–957);
  * Prop 7.1, spatial links (l.1008–1025).

### 4.2 Imported results (each located and checked for exact hypotheses and quantifiers)

| Used at | Imported statement | Companion lines | Status |
|---|---|---|---|
| l.414–440 | [PE] Thm 1.1, conditional independence of half-spaces given a slice | PE l.186–202 | matches (qualitative) |
| l.429–443 | [PE] §7.2 Gaussian factorisation | PE l.1580–1672 | matches; `σ² = 1/β` re-derived (`Φ = √(2u)ρ`, `u = β/4`) |
| l.478–485 | [CC] Thm 1.3, slice concentration | CC l.262–273 | applied to `H = U + ξ` at variance `1/β`, as stated |
| l.486–493 | [CC] reflection positivity and small ball | CC l.578–856 | extended to **two** noise fields by assertion (G2) |
| l.494–511 | [CC] Thm 1.4 and the regularity condition | CC l.312–348, l.1577–1585 | proved only at variance `1/β` (G1) |
| l.512–530 | [CC] stability, transition, `ℒ ≤ Cs₀` | CC l.1587–1609, l.1827–1913, l.2298–2376 | matches; the event inclusion is implicit (G3) |
| l.531–546 | [CC] face average `W_D ≤ C log(2+r)/β` | CC l.2492–2517, l.2797 | matches |
| l.560 | [CC] §8.4 first-failure induction | CC l.3034–3177 | adaptation asserted (G1) |

### 4.3 Re-derived and correct

* **Lemma 2.1 core (l.339–400):** the `M, A, B, E` decomposition, `M ≤ A`, the constants
  `1/3` and `3/2`, sharpness, and the MGF via Jensen.
* **Three-copy triangle bound (l.405–410).** **Machine-checked: see §6.**
* **Middle gauge (l.420–459):** `g^*hg' = γ(X)^*γ(Y)`, and the weighting `f(X)f(Y)` preserves
  the bridge.
* **Lemma 4.1 (l.679–767):**
  * `Δ ↦ Δ^*` under `V ↔ W`;
  * `Re(w²) = 2(Re w)² − |w|²`, and `Re(ΔK^*) = (|H₁| − |H₂|)|Δ|²/4` (l.728–733), **both
    machine-checked: see §6**;
  * `‖b‖₁ ≤ R^{1/2}‖b‖_{6/5}`.
* **Lemma 5.1 (l.813–895):**
  * reversibility of the orientation-enlarged chain;
  * the cosh bounds;
  * `w(T^m) ≤ 2w(T)^m` (Carathéodory), hence `‖T^m‖ ≤ 4w(T)^m`;
  * the Gaussian-`λ` variance `2c₄β/(mD₀²)`.
* **Proofs of Thms 1.2–1.3 (l.897–948).** Also checked: Prop 6.1
  (`Σ_l(1 + Tl/r) ≤ C(log r + T)`), §7.1–§7.3, and §7.4 (mean-value property of a
  holomorphic function under a radial Gaussian on `ℝ⁸`, with variance `2/β` matching
  `ξ − η`).

### 4.4 Issues

* **G1 (needs a written proof, l.549–564; the main conditional point).** Every
  frame estimate in (ii)–(iv) needs [CC] Thm 1.4, `ℒ ≤ Cs₀`, and the `W_D` bound at noise
  variance **`2/β`**, because `V = U + ξ + η` (l.201–203). [CC] proves them only at `1/β`
  (CC l.240–241). The paper admits this (l.549–551) and gives a one-paragraph adaptation:
  *"the first is identical and the others hold with absolute factors … the same induction
  … works with a larger threshold constant and smaller `c₁`"*.
  * I checked the list of probabilistic inputs actually used in [CC] §§5–8 against the
    paper's list: slice concentration, small ball, plaquette moments, and Gaussian tails
    and second moments of `V − U`. The lists match, so the adaptation is credible.
  * The design forces this route: §7 needs `Y − U` independent of `(U, V)`, so [CC] Thm 1.4
    has to be redone at `2/β`.
  * It is still a long induction that is asserted rather than proved.
  * *Fix:* state [CC] Thms 1.3–1.4 for variance `κ/β` with `κ ∈ [1, 2]`, tracking constants.
* **G2 (low risk, l.486–493).** Reflection positivity and the small-ball bound for
  functions of two independent noise fields `(V, Y)` are asserted. [CC]'s proof integrates
  off-seam errors separately (CC l.720–726, l.764–766), and that argument works verbatim
  for two fields. It should be written out.
* **G3 (low risk, l.526–528).** "RMS `≤ C/√β` with the indicator of `𝒜₀`" needs `𝒜₀` to be
  contained in [CC]'s final induction event (CC l.3083–3086, l.3188–3189). Lines 509–511
  say only that `𝒜₀` "can include" the noise bounds. The inclusion should be stated.
* **G4 (abstract mismatch, l.133–137 vs l.320–337).** The "dimension-free inequality"
  ((e:third), (e:poin), (e:mgf)) is never used downstream. Lemma 4.1 uses only (e:pair),
  (e:triple) and pointwise Gaussian concentration (l.746–766), so the abstract's "applying
  it" is misleading.
* **G5 (garbled, l.253–256).** "Failure to have unique frames …, `|H_t| ≥ 3/4`, and all `Q`
  … near one" should read "failure of each of: unique frames, `|H_t| < 3/4`, all `Q` near
  one".
* **G6 (consistency, l.951–952 vs l.1451–1452, l.959–960).** For `G = g_D · a` to be a
  single gauge, the cube `D` must be the same throughout. Prop 6.1 uses "a fixed
  sufficiently large multiple of `⌈L⌉`", while the proof of Thm 1.1 uses `1000⌈L⌉`. The
  time enlargement is never specified.
* **G7 (measurability, l.775–777).** Off the regular set the paper needs a measurable
  choice of minimiser (a measurable argmin on a compact set). This is standard and the
  relevant steps are killed anyway, but it should be stated.
* **G8 (implicit union bound, l.980–981, l.793).** The survival cut `d ≤ D₀` depends on
  the profile, so the bound `e^{CT} L e^{−cβ} ≤ e^{−3T}` is implicit. It holds once
  `c₀ < c/(C + 3)`.
* **G9 (cosmetic, l.689).** The path bound `6ε` can be `4ε`.

No hidden `β`-, box- or volume-dependence of absolute constants: the `R³`-row union bound in
Lemma 4.1 needs `R ≤ e^{cε²β}`, which is assumed (l.643–645). No limit exchanges are made.

### 4.5 Lean targets

1. Three-copy triangle bound (l.405–410, l.761–765): if `‖h_a + h_b‖ ≤ A + ε(‖h_a‖ + ‖h_b‖)`
   for all distinct `a, b ∈ Fin 3` and `ε < 1/3`, then `‖h_i‖ ≤ 3A/(2 − 6ε)`.
2. Lemma 2.1 core inequalities (l.372–384); the quaternion identities (l.728–733).
3. Cosh bounds (l.866–870); `Σ_{k≤K}(1 + 2^kT/2^K) ≤ K + 1 + 2T` (l.988–989).
4. (Harder) `w(T^m) ≤ 2w(T)^m` on a finite-dimensional complex space (l.874–887).

---

## 5. `WindingTransfer.tex` — the physical transfer spectrum is seen by winding/path observables

**Verdict: `MINOR FIXES`.** I found no mathematical error in Thms 1.1–1.2 or in the
supporting machinery (Lemma 2.1, Thm 3.1 with §§4–5, Lemma 6.1, box growth, the finite
alphabet). The proofs never assume a unique Gibbs state, clustering or mixing. They use
only local Gibbs equations, reflection positivity, time-translation invariance and gauge
invariance, so every result holds **separately for each weak-limit state**.

### 5.1 Statements checked

* **Setup (l.96–127).** `G` is compact connected with perfect Lie algebra, `ρ` is faithful
  unitary of dimension `m`, and `β > 0`. Each `Λ_i` is `ℤ` or `ℤ/n_iℤ` with `n_i ≥ 3`. The
  state is **any** weak limit of periodic Wilson laws, and `b ≥ 1` is any sampling
  interval. The physical space is `1_{(0,1]}(T)ℋ`.
* **Thm 1.1 (l.129–163).** For straight grid edges, `1_{(0,1]}(T)ℋ ⊆ Jℋ_obs`. On the
  positive spectral part the observed transfer is unitarily equivalent to `T^b`, with
  multiplicities. On a torus, `K = ℋ^{G^{V∖{o}}}`.
* **Thm 1.2 (l.172–205).** On `ℤ³`, for every `b ≥ 1` and `β > 0`, the path
  `e₁e₂e₃e₃` with its endpoint transports generates `P_gℋ`. A `β`-independent function of
  8 links with at most `4m² + 1` values has positive transfer `≅ T²|_phys`. Also
  `M_n > 0` and `M_{n+1}/M_n ↑ ‖T|_{Ω^⊥}‖²`.
* **Secondary results.**
  * Thm 7.1 (l.1269–1277): strict loss of finite memory.
  * Thm 8.1 (l.1380–1411): `|γ − r^{2b}| ≤ C₀δ²`, uniform in box, volume, `b` and `β`.
  * Cor 8.2 (l.1420–1431).
  * Thm 9.1 (l.1910–1937).
  * Cor 9.2 (l.2113–2131): conditional.
  * Thm 10.1 (l.2251–2257): zero-flux sector.
  * Thm 10.3 (l.2418–2431): conditional.

### 5.2 Re-derived and correct

* **§2.** Peter–Weyl positivity and injectivity of `K_B` (l.251–260); Haar independence of
  the temporal-gauge frames (l.262–273); the multiplier bound; Lemma 2.1 cancellations,
  including the harmless `1/Z(rest)` factor (l.373–413).
* **§§3–5.**
  * The reduction to `F(u)A(uv^{−1}) = A(uv^{−1})F(v)^*` block by block.
  * Lemma 4.1: `Re Φ = −½Σ‖U_r − U_{r−1}‖²`, `|det B_t| ≥ e^{−C|t|}`, and the stabiliser
    argument via `centraliser(T) = T`.
  * The weight comparison (l.761–775).
  * **The bracket identity, including its sign** (right-invariant fields satisfy
    `[∂_X, ∂_Y] = −∂_{[X,Y]}`, which cancels against the reversed operator order;
    l.789–796).
  * The `k → ∞` limit using perfectness of `𝔤`; the Vandermonde step (l.814–817).
  * Completion of the lift `P̂ = M(I ⊗ R₀)M^{−1}` (l.822–857).
* **§6.** Lemma 6.1 including the `m₀` constants; box filling; the four-link growth
  (l.1026–1096).
* **Finite alphabet and §§7–10.** Code law, matching moments, the rank-one Gram reduction,
  the existence of the rate by log-convexity, Lemma 10.2, flux domination, and
  `(λ_j/λ_i) ≤ e^{−(1−η−b)g}` (because `(1 − s)e^s` is decreasing).

### 5.3 Issues

* **W1 (foundations sketched, l.275–306, l.326–342).** Three foundational steps are
  compressed: the DLR equations for `X` (one sentence), reflection positivity (checked
  only on finite spatial tori with a seam), and `T = S P_g` (eq. 336, two sentences). All
  are true. *Fix:* cite Osterwalder–Seiler positivity for even time periods, pass to weak
  limits on continuous local tests, and write out the average over `A(1)`.
* **W2 (scope, l.63–66, l.108).** "The full physical transfer spectrum on the infinite
  lattice" means the spectrum of `T` *for each subsequential weak limit*. Different limits
  may give different `T`, for example under phase coexistence. A mixture gives a
  degenerate eigenvalue 1, which `M_n` detects. The abstract should say this.
* **W3 (lemma used outside its hypotheses, l.2269–2275 vs l.880–886).** Lemma 6.1 is stated
  and proved for two **adjacent** observed edges. Thm 10.1 applies "the argument of Lemma
  6.1" to the **opposite** sides of a plaquette: the two observed open-box links, with the
  wrap links `U, V` unobserved. I re-ran the argument with `O` equal to the two opposite
  observed links.
  * Mixed centering leaves `Re Tr ρ(aUbV^{−1}) − m₀`.
  * The common plaquette is unique because `n_j ≥ 3`.

  So the conclusion holds, but an opposite-edge version of Lemma 6.1 must be stated and
  proved.
* **W4 (informal hypotheses, l.2113–2131, l.2190–2200).** Cor 9.2 assumes, without
  defining them, two things: that `ν` is the spectral measure of a continuum Hamiltonian on
  a total set of word vectors, and the setting of the "phase" mixture together with its
  continuity. As a conditional statement it is correct, but it is not precise. Thm 10.3
  inherits this.
* **W5 (compressed, l.1337–1348).** The extension of Thm 7.1 to the ungauged process needs
  three steps. First, anchoring the gauge at time `nb` makes `D(n)` independent Haar.
  Second, by gauge invariance the law of the anchored `Z` does not depend on the anchor.
  Third, apply weak union.
* **W6 (compressed, l.1502–1509).** The joint near-Haar bound for three chains sharing
  corner plaquettes is correct. Each single-chain bound holds conditional on everything
  off that chain, so the product of the three conditional factors should be written out.
* **W7 (sketch, l.1723–1752).** (submult) follows from the bounded `S^b` transition
  density relative to `μ ⊗ μ`. The Perron–Frobenius step (l.1731–1737, cited again at
  l.1862) belongs in a lemma.
* **W8 (grammar, l.701–704, l.662–663).** l.701–704 should state
  `exp(W) − I − W = R(W)W` with `‖R(W)‖ = O(|W|)`. At l.662–663 only
  `|e^{aΦ}| = e^{a Re Φ}` is used.
* **W9 (misleading, l.441–443).** `P` acts on the OS space `ℋ`, not on a slice Hilbert
  space.
* **W10 (notation).** Several letters carry many meanings: `d, b, R, H, m, Q, K, A, D`
  (`D` alone has six). This is a genuine readability hazard.

No constant depends on the volume. The constant `D` in (submult) is used only for existence
of a limit, and limit orders are stated explicitly (Cor 8.2, l.1443).

### 5.4 Lean targets

1. Bracket identity for commuting families of Lie homomorphisms (l.789–796).
2. Vandermonde vanishing: if the `c_r` are distinct and nonzero and `Σ_r c_r^k v_r = 0`
   for `k = 1..n`, then every `v_r = 0` (l.814–817).
3. Unitary trace maximum `‖U − 1‖²_F = 2m − 2 Re tr U` (l.922–924).
4. Discrete Dirichlet identity
   `Re Σ⟨U_{r−1}, U_r⟩ − Σ‖U_r‖² = −½Σ‖U_r − U_{r−1}‖²` when `U₀ = U_l = 0` (l.654–661).
5. Variance identity `Σ p_i‖w_i − w̄‖² = 1 − ‖w̄‖²` for unit `w_i` (l.1490).
6. Thermal arithmetic (l.2008–2009) and log-convex moments of a PSD operator
   (l.1246–1247, l.1776–1778).

---

## 6. Machine-checked results and trust boundary

Every listed theorem compiles under `lake build` with `warningAsError = true`.
`#print axioms` (in `Checks.lean`) reports only `propext`, `Classical.choice` and
`Quot.sound`. The files contain no `sorry`, `admit` or new axioms.

**Trust boundary.** Classical analysis that is not yet in Mathlib enters only through
explicit hypothesis structures in `YangMillsLattice/Interfaces.lean`, each carrying a
citation. Any theorem that uses one takes it as an *argument*, so `#print axioms` cannot
hide it. Status key: ✅ compiled and checked; ⏳ planned (not yet compiled, so not a claim).

### 6.1 `Kernels.lean` — PSD kernels on a finite sample space ✅

| Lean name | Content | Paper use |
|---|---|---|
| `posSemidef_hadamard` | Schur product theorem (`A, B ⪰ 0 ⇒ A ⊙ B ⪰ 0`) | NeutralMode l.380–410 |
| `hprod_posSemidef` | finite Hadamard products of PSD kernels are PSD | NeutralMode §2 |
| `hprod_sub_posSemidef` | `A_j ⪰ B_j ⪰ 0 ⇒ ∘A_j ⪰ ∘B_j` (Loewner monotonicity) | NeutralMode §2 |
| `qf_le_of_posSemidef_sub` | Loewner order ⇒ quadratic-form order | — |

### 6.2 `Interfaces.lean` — explicit hypothesis structures ✅

* `GaussianTiltRealization E ι m f κ ε s B₀`. A finite set `ι` of test configurations is
  realised in a real inner-product space `E`. The fields are:
  * the PSD, entrywise non-negative kernels `H`, `k_j`, `k*_j`;
  * Gram identities for the superposition and the two tilted superpositions;
  * the tilt operator `Q_−`, symmetric and positive, with a right inverse;
  * the **inverse domination** `⟨y, Q_−^{−1}y⟩ ≤ (1 − s²B₀²)^{−m}⟨y, Q_+ y⟩`;
  * the **local approximation** `|a_j − ½(f_j(u) + f_j(v))k_j| ≤ ε k*_j` (NeutralMode
    Lemma 2.2), with `κ k_j ⪰ k*_j`.

  Citations: Aronszajn, *Trans. AMS* 68 (1950) §I.2 (reproducing-kernel realisation);
  Reed–Simon I §II.4, Thm VII.3, §VIII.10 (tensor products, functional calculus for
  commuting self-adjoint multipliers); Rudin, *Fourier Analysis on Groups* §1.4.3
  (positive-definite characters). `approx` is paper-internal; it is hand-verified in §1.2.

### 6.3 `GaussianSuperposition.lean` — NeutralMode §2–§3, §7 ✅

| Lean name | Content |
|---|---|
| `tilt_kernel_bound` | `qf(tilted) F ≤ e^{−sηm}(1 + κsεe^s)^m qf(super) F` for `F` supported on the `η`-separated set (the binomial/Schur expansion of Thm 2.1) |
| `expansion_factor_le` | `e^{−sηm}(1 + κsεe^s)^m ≤ e^{−sηm/2}` when `κεe ≤ η/2`, `0 ≤ s ≤ 1` |
| `prod_inv_one_sub_le`, `diagonal_inverse_domination` | `Π(1 − s t_j)^{−1} ≤ (1 − s²B₀²)^{−m} Π(1 + s t_j)` for `|t_j| ≤ B₀`, `sB₀ < 1` |
| `exists_tilt_parameter` | for `η > 0`, `B ≥ 1` there is `s ∈ (0,1]`, `sB ≤ ½`, `(1 − s²B²)^{−1} ≤ e^{sη/2}` |
| `abstract_tilt` | Cauchy–Schwarz through `Q_−`: `⟨Φ,Ψ⟩² ≤ ρ²c‖Φ‖²‖Ψ‖²` |
| `tensor_exponential_separation(_abs)` | **Thm 2.1 core:** for test vectors supported on `{Σf_j ≥ ηm}` and `{Σf_j ≤ −ηm}`, `|⟨F, super G⟩| ≤ e^{−sηm/4} ‖F‖ ‖G‖` (given a `GaussianTiltRealization`) |
| `indicator_covariance` | for `{0,1}`-valued `F, G` with equal means `p`: `Cov(F,G) = (p − p²) − E|F − G|/2` (§7, l.1051–1073) |
| `variance_lower`, `window_fraction_check` | `p ∈ [⅓, ⅔] ⇒ p − p² ≥ 2/9`; `(1 − 24δ)(1 − δ) > ½` at `δ = 10^{−3}` |
| `gap_le_of_covariance`, `transfer_gap_upper_bound` | **variational transfer-gap upper bound:** if `‖Tx‖ ≤ e^{−E}‖x‖` on a `T`-invariant subspace containing `ψ₂`, `‖ψ_i‖² ≤ v`, and `⟨ψ₁, Tⁿψ₂⟩ ≥ v − ε/2` (`0 ≤ ε ≤ v`), then `E ≤ ε/(v n)` (§7, l.1073–1090) |
| `cos_le_exp_neg_sq_div_two`, `odd_pow_cos_le_exp` | `cos θ ≤ e^{−θ²/2}` on `[0, π/2]`; `cos^{2p+1} θ ≤ e^{−pθ²}` on `[0, π]` |
| `one_sub_pow_le`, `one_sub_le_pow` | `1 − wⁿ ≤ n(1 − w)` for `|w| ≤ 1`; `w ≥ 1 − θ²/2`, `θ² ≤ 2 ⇒ wⁿ ≥ 1 − nθ²/2` |

### 6.4 `SliceEntropy.lean` — PlaneEntropy finite cores ✅

| Lean name | Content | Paper use |
|---|---|---|
| `kl_nonneg`, `kl_eq_zero_iff` | Gibbs' inequality `D(p‖q) ≥ 0`, with equality iff `p = q` (finite alphabet, `q = 0 ⇒ p = 0`, equal total mass) | throughout |
| `kl_le_chiSq` | `D(p‖q) ≤ Σ (p − q)²/q` | l.1303–1307 |
| `condMI_nonneg`, `condMI_eq_zero_iff` | `I(X;Y|Z) ≥ 0`, and `I(X;Y|Z) = 0 ⟺ P(x,y,z)P(z) = P(x,z)P(y,z)` for all `x, y, z` | finite form of Thm 1.1 / (2.2) |
| `condEnt_nonneg`, `condEnt_eq_zero_iff(_exists_fun)` | `H(Y|X) ≥ 0`, and `H(Y|X) = 0 ⟺ ∃ f, P(x,y) = 0` for `y ≠ f x` | finite core of (1.4) |
| `antitone_cesaro_const` | `d` non-increasing, Cesàro means `→ L`, `d 0 ≤ L` ⇒ `d ≡ L` | Lemma 2.1, l.505–512 |
| `telescoping_rate_bound` | `e ≥ 0` non-increasing, `e 1 ≤ C`, `r ↦ e(r − m) − e(r)` non-increasing ⇒ `e(ℓ − m) − e(ℓ) ≤ 2Cm/ℓ` for `m ≥ 1`, `ℓ ≥ 2m` | Lemma 5.1, l.1043–1050 |

These are the finite-volume statements. Passing to entropy *rates* (issue **P1**) is not
formalised. Note on Lemma 5.1: `e` depends on `ℓ` through the grid `Y`. The telescoping
uses `e_ℓ(ℓ − im)`, `0 ≤ i ≤ R`, for a fixed grid, which is exactly what the paper says at
l.1043–1044 ("the grid is held fixed and only the distant cut is moved"). The bound
`e_ℓ(1) ≤ C` must be uniform in `ℓ` (l.1015–1016).

### 6.5 `CoulombEstimates.lean` — CoulombCubes gauge/potential comparison; GaussianBridge algebra ✅

| Lean name | Content | Paper use |
|---|---|---|
| `edge_excess`, `re_star_mul_skew` | `Re A − Re(p^*Aq) = (a/2)|q − p|² − Re(p^*jq)` for unit `p, q`, `A = a + j` (`j` imaginary); `Re(p^*jq) = −Re(q^*jp)` | CC (e:qa), l.299–305 |
| `transition_identity` | `Au_y = u_xB`, `A^*u_x = u_yB^*` ⇒ `(a + b)(u_y − u_x) = (u_x + u_y)k − j(u_x + u_y)` | CC (e:transition), l.1799–1803 |
| `unit_cutoff_identity` | `‖ζ_xu_x − ζ_yu_y‖² = ζ_xζ_y‖u_x − u_y‖² + (ζ_x − ζ_y)²` for unit `u` (any real inner-product space) | CC l.1857 |
| `excess_sum_identity` | the excess of `gu` in problem `V`, plus the excess of `g` in problem `W`, equals `Σ_e Re(g_x^*(V_e − W_e)g_y(1 − u_yu_x^*))` (any finite oriented graph) | CC Lemma 4.2, l.1602–1606 |
| `stability` | **Lemma 4.2 (stability):** unit frames with unit relative field `u`; if both excesses are `≥ ¼‖du‖₂²`, then `‖du‖₂² ≤ 4‖V − W‖₂²` | CC (e:stability), l.1587–1608 |
| `face_recursion`, `one_sub_re_eq_normSq` | `Re(UP_iV^*) − Re P_i = (Re B − 1)Re P_i − Im B·Im P_i` with `B = V^*U`; `1 − Re B = |B − 1|²/2` for unit `B` | CC §8, l.2989–2999 |
| `one_sub_normSq_le`, `two_one_sub_re_avg`, `one_sub_sum_le_prod`, `normSq_list_prod` | `1 − |R|² ≤ 2(1 − Re R)`; `2(1 − Re av P) = av|1 − P|²` for unit `P`; `Π x_i ≥ 1 − Σ(1 − x_i)` on `[0,1]`; `|ΠR_i|² = Π|R_i|²` | CC §9, l.3296–3302 |
| `smallball_sum` | `B(ΣF_j, ΣF_j) ≤ J Σ B(F_j, F_j)` for a symmetric positive bilinear form | CC (e:smallball), l.849–854 |
| `concave_ratio_antitone`, `concave_secant`, `slope_le_secant`, `slope_exists` | discrete concave `H` with `H(0) ≥ 0`: `H(R)/R` is non-increasing; the secant bound for `R₁ < R₀ ≤ R`; any limit of `H(R)/R` is at most the secant slope; for `H ≥ 0` the limit exists | CC Thm 1.2 slope, l.3958–3991 |
| `three_copy_bound` | `‖h_a + h_b‖ ≤ A + ε(‖h_a‖ + ‖h_b‖)` for distinct `a, b ∈ Fin 3`, `0 ≤ ε < 1/3` ⇒ `‖h_i‖ ≤ 3A/(2 − 6ε)` | GB l.405–410, l.761–765 |
| `re_mul_self`, `inner_diff_avg`, `re_diff_mul_star_avg` | `Re(w²) = 2(Re w)² − |w|²`; `Re((a − b)((r₁a + r₂b)/2)^*) = (r₁ − r₂)|a − b|²/4` for unit `a, b` | GB l.728–733 |

Two remarks on fidelity:

* `stability` takes ¼-coercivity of both excesses as hypotheses. In the paper these
  follow from the discrete CLMS estimate (issue **C1**, not formalised) together with
  `a_e ≥ 1 − CM` (issue **C7**).
* `three_copy_bound` needs `ε ≥ 0`, which holds in the paper. Without it the stated
  constant is false. For example, with `ε < 0` and `A > 0` the hypotheses allow
  `‖h_i‖` close to `3A/2 > 3A/(2 − 6ε)`.

### 6.6 What is *not* machine-checked

Every infinite-volume, measure-theoretic or Lie-theoretic step is outside the current
scope, and none is assumed anywhere in the Lean code as a fact. This covers:

* Gibbs measures and weak limits;
* entropy rates (P1);
* the discrete CLMS estimate (C1);
* reflection positivity (W1, C2);
* Peter–Weyl;
* the analytic continuation of WindingTransfer §4;
* the doubled-variance adaptation of [CC] Thm 1.4 used by GaussianBridge (G1).

Lean theorems that need such input take it as an explicit hypothesis or as a field of an
`Interfaces.lean` structure, and the hypothesis is visible in the theorem's signature.
