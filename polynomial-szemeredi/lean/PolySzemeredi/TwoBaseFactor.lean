import Mathlib

/-!
# `templates.tex` §5–6: algebra of the two bases and right-invariant cancellation

This file formalizes, unconditionally, the Lie-theoretic and metric bookkeeping
of §5 ("Factoring with two base variables", l.634–776) and of §6 (l.866–888):

* **Grading** (l.688–700). On monomials `X^a Z^b` the grade is
  `(a, 𝟙_{b>0})`. Multiplication adds first indices and takes the maximum of
  second indices (`grade_mul`).
* **A restriction** (l.729–765). Let `ℓ` be a linear form killing `[𝔲,𝔲]`.
  * `𝔲 ∩ ker ℓ` is a Lie subalgebra (`kerRestrict`).
  * It is a proper subspace when `ℓ ≠ 0` on `𝔲` (`finrank_kerRestrict_lt`).
  * It is graded when `𝔲` is and `ℓ` is supported on one component
    (`kerRestrict_graded`).
  * Hence there are at most `dim 𝔭` restrictions (`restrictions_le_dim`).
* **"All bracket terms are killed"** (l.757–759). If `log h'` differs from
  `log h - D - C₀` by an element of `span[𝔲,𝔲]`, with
  `D = (ℓ(log h) - r)U`, `C₀ = rU` and `ℓ(U) = 1`, then `ℓ(log h') = 0`
  (`ell_log_h'_eq_zero`). That the difference lies in `span[𝔲,𝔲]` is the
  Baker–Campbell–Hausdorff formula, which is not in Mathlib; it enters here
  only as the hypothesis `hBCH`.
* **New scales** (l.747–756). With `L' = L^{1/(2sd)}`, `(L')^b ≤ L^{1/d}` for
  `1 ≤ b ≤ 2s`. So the test bound gives coefficient bounds
  `R₁ H^{-a} (L')^{-b}` (`scale_after_restriction`), and smoothness weights
  multiply (`weight_mul`).
* **Right-invariant cancellation** (l.884–888). For a right-invariant metric
  and a test that is Lipschitz along the quotient map,
  `|F(π(εg)) - F(π(ε₀g))| ≤ K d(ε, ε₀)` for *every* `g`
  (`right_invariant_cancel`): the unbounded right translation cancels.

Not formalized: nilmanifolds, the factorization (5.3), the rational height
estimates, and Lemma 6.1's statement about horizontal forms on `𝔴`.
-/

open Finset BigOperators

namespace PolySzemeredi.TwoBaseFactor

/-! ### The grading `(a, 𝟙_{b>0})` -/

/-- The grade of the monomial `X^a Z^b`. -/
def grade (a b : ℕ) : ℕ × ℕ := (a, if 0 < b then 1 else 0)

/-- The bracket of graded pieces adds first indices and takes the maximum of
second indices (`templates.tex` l.696–698). -/
theorem grade_mul (a b a' b' : ℕ) :
    grade (a + a') (b + b') = ((grade a b).1 + (grade a' b').1,
      max (grade a b).2 (grade a' b').2) := by
  simp only [grade, Prod.mk.injEq, true_and]
  by_cases hb : 0 < b <;> by_cases hb' : 0 < b' <;> simp [hb, hb']

/-! ### One restriction -/

section Restriction

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]

/-- `𝔲 ∩ ker ℓ`, for a linear form `ℓ` killing `[𝔲,𝔲]`, is a Lie subalgebra. -/
def kerRestrict (U : LieSubalgebra ℚ L) (ℓ : L →ₗ[ℚ] ℚ)
    (hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0) : LieSubalgebra ℚ L where
  carrier := {z | z ∈ U ∧ ℓ z = 0}
  add_mem' := fun {x y} hx hy => ⟨U.add_mem hx.1 hy.1, by rw [map_add, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, map_zero ℓ⟩
  smul_mem' := fun c x hx => ⟨U.smul_mem c hx.1, by rw [map_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨U.lie_mem hx.1 hy.1, hℓ x hx.1 y hy.1⟩

lemma mem_kerRestrict {U : LieSubalgebra ℚ L} {ℓ : L →ₗ[ℚ] ℚ}
    {hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0} {z : L} :
    z ∈ kerRestrict U ℓ hℓ ↔ z ∈ U ∧ ℓ z = 0 := Iff.rfl

/-- `ℓ` kills the whole span of brackets of `𝔲`. -/
lemma ell_span_bracket (U : LieSubalgebra ℚ L) (ℓ : L →ₗ[ℚ] ℚ)
    (hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0) {z : L}
    (hz : z ∈ Submodule.span ℚ {w | ∃ x ∈ U, ∃ y ∈ U, w = ⁅x, y⁆}) : ℓ z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw => obtain ⟨x, hx, y, hy, rfl⟩ := hw; exact hℓ x hx y hy
  | zero => exact map_zero ℓ
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

/-- **The new subalgebra is strictly smaller** (`templates.tex` l.760–761). -/
theorem finrank_kerRestrict_lt [FiniteDimensional ℚ L] (U : LieSubalgebra ℚ L)
    (ℓ : L →ₗ[ℚ] ℚ) (hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0) (hne : ∃ u ∈ U, ℓ u ≠ 0) :
    Module.finrank ℚ (kerRestrict U ℓ hℓ).toSubmodule < Module.finrank ℚ U.toSubmodule := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (fun z hz => hz.1) ?_
  intro h
  obtain ⟨u, hu, hℓu⟩ := hne
  have : u ∈ (kerRestrict U ℓ hℓ).toSubmodule := by rw [h]; exact hu
  exact hℓu this.2

/-- **Gradedness is preserved** (`templates.tex` l.760). Suppose `π_c` are
linear projections with `∑_c π_c = id` that preserve `𝔲`, and `ℓ` vanishes
on `π_c 𝔲` for `c ≠ c₀`. Then each `π_c` preserves `𝔲 ∩ ker ℓ`. -/
theorem kerRestrict_graded {ι : Type*} [Fintype ι] [DecidableEq ι] (U : LieSubalgebra ℚ L)
    (ℓ : L →ₗ[ℚ] ℚ) (hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0)
    (π : ι → L →ₗ[ℚ] L) (hsum : ∀ x, ∑ c, π c x = x) (hU : ∀ c, ∀ x ∈ U, π c x ∈ U)
    (c₀ : ι) (hsupp : ∀ c ≠ c₀, ∀ x ∈ U, ℓ (π c x) = 0) :
    ∀ c, ∀ x ∈ kerRestrict U ℓ hℓ, π c x ∈ kerRestrict U ℓ hℓ := by
  intro c x hx
  refine ⟨hU c x hx.1, ?_⟩
  by_cases hc : c = c₀
  · subst hc
    have h1 : ℓ x = ∑ c', ℓ (π c' x) := by rw [← map_sum, hsum]
    rw [Finset.sum_eq_single c (fun c' _ hc' => hsupp c' hc' x hx.1) (by simp)] at h1
    rw [← h1, hx.2]
  · exact hsupp c hc x hx.1

/-- **At most `dim 𝔭` restrictions** (`templates.tex` l.767). Along a chain of
subspaces whose dimensions strictly decrease, the number of steps is at most
the initial dimension. -/
theorem restrictions_le_dim (dimSeq : ℕ → ℕ) (n : ℕ)
    (hdec : ∀ i < n, dimSeq (i + 1) < dimSeq i) : n ≤ dimSeq 0 := by
  have : ∀ i ≤ n, dimSeq i + i ≤ dimSeq 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih => have := hdec i (by omega); have := ih (by omega); omega
  have := this n le_rfl; omega

/-- **All bracket terms are killed** (`templates.tex` l.757–759). Put
`D = (ℓ(log h) - r)U` and `C₀ = rU` with `ℓ(U) = 1`, and suppose `log h'` differs
from `log h - D - C₀` by an element of the span of `[𝔲,𝔲]` (the BCH formula,
hypothesis `hBCH`). Then `ℓ(log h') = 0`. -/
theorem ell_log_h'_eq_zero (U : LieSubalgebra ℚ L) (ℓ : L →ₗ[ℚ] ℚ)
    (hℓ : ∀ x ∈ U, ∀ y ∈ U, ℓ ⁅x, y⁆ = 0) (logh logh' Uvec : L) (r : ℚ) (hUvec : ℓ Uvec = 1)
    (hBCH : logh' - (logh - (ℓ logh - r) • Uvec - r • Uvec) ∈
      Submodule.span ℚ {w | ∃ x ∈ U, ∃ y ∈ U, w = ⁅x, y⁆}) :
    ℓ logh' = 0 := by
  have h := ell_span_bracket U ℓ hℓ hBCH
  simp only [map_sub, map_smul, hUvec, smul_eq_mul, mul_one] at h
  linarith

end Restriction

/-! ### New scales and smoothness weights -/

/-- `(L')^b ≤ L^{1/d}` for `L' = L^{1/(2sd)}`, `L ≥ 1`, `1 ≤ b ≤ 2s`
(`templates.tex` l.749–751). -/
theorem scale_after_restriction (L : ℝ) (hL : 1 ≤ L) (s d b : ℕ) (hs : 0 < s) (hd : 0 < d)
    (hb : b ≤ 2 * s) :
    (L ^ (1 / (2 * s * d : ℝ))) ^ b ≤ L ^ (1 / (d : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (b : ℝ) ≤ 2 * s := by exact_mod_cast hb
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hd']
  nlinarith

/-- From the test `|ℓ(log h) - r| ≤ R₁ H^{-a} L^{-1/d}`, the coefficient of a
monomial `X^a Z^b` with `1 ≤ b ≤ 2s` in `D = (ℓ(log h)-r)U`, where `U` has
coefficient `≤ R'`, is at most `R₁R' H^{-a} (L')^{-b}` (`templates.tex`
l.747–751). -/
theorem coeff_bound_after_restriction (L H R₁ R' t u : ℝ) (hL : 1 ≤ L) (hH : 0 < H)
    (s d a b : ℕ) (hs : 0 < s) (hd : 0 < d) (hb : b ≤ 2 * s) (hR₁ : 0 ≤ R₁)
    (ht : |t| ≤ R₁ * (H ^ a)⁻¹ * (L ^ (1 / (d : ℝ)))⁻¹) (hu : |u| ≤ R') :
    |t * u| ≤ R₁ * R' * (H ^ a)⁻¹ * ((L ^ (1 / (2 * s * d : ℝ))) ^ b)⁻¹ := by
  have hscale := scale_after_restriction L hL s d b hs hd hb
  have hpos : 0 < (L ^ (1 / (2 * s * d : ℝ))) ^ b := by
    apply pow_pos; exact Real.rpow_pos_of_pos (by linarith) _
  have hinv : (L ^ (1 / (d : ℝ)))⁻¹ ≤ ((L ^ (1 / (2 * s * d : ℝ))) ^ b)⁻¹ :=
    inv_anti₀ hpos hscale
  have hR' : 0 ≤ R' := le_trans (abs_nonneg _) hu
  rw [abs_mul]
  calc |t| * |u| ≤ (R₁ * (H ^ a)⁻¹ * (L ^ (1 / (d : ℝ)))⁻¹) * R' :=
        mul_le_mul ht hu (abs_nonneg _) (le_trans (abs_nonneg _) ht)
    _ ≤ (R₁ * (H ^ a)⁻¹ * ((L ^ (1 / (2 * s * d : ℝ))) ^ b)⁻¹) * R' := by
        apply mul_le_mul_of_nonneg_right _ hR'
        apply mul_le_mul_of_nonneg_left hinv
        exact mul_nonneg hR₁ (inv_nonneg.mpr (pow_nonneg hH.le _))
    _ = R₁ * R' * (H ^ a)⁻¹ * ((L ^ (1 / (2 * s * d : ℝ))) ^ b)⁻¹ := by ring

/-- **Weights multiply under products of monomials** (`templates.tex`
l.761–763): bounds `|c| ≤ R H^{-a} L^{-b}` are submultiplicative. -/
theorem weight_mul (H L R₁ R₂ c₁ c₂ : ℝ) (a₁ b₁ a₂ b₂ : ℕ)
    (h₁ : |c₁| ≤ R₁ * (H ^ a₁)⁻¹ * (L ^ b₁)⁻¹) (h₂ : |c₂| ≤ R₂ * (H ^ a₂)⁻¹ * (L ^ b₂)⁻¹) :
    |c₁ * c₂| ≤ (R₁ * R₂) * (H ^ (a₁ + a₂))⁻¹ * (L ^ (b₁ + b₂))⁻¹ := by
  rw [abs_mul]
  calc |c₁| * |c₂| ≤ (R₁ * (H ^ a₁)⁻¹ * (L ^ b₁)⁻¹) * (R₂ * (H ^ a₂)⁻¹ * (L ^ b₂)⁻¹) :=
        mul_le_mul h₁ h₂ (abs_nonneg _) (le_trans (abs_nonneg _) h₁)
    _ = (R₁ * R₂) * (H ^ (a₁ + a₂))⁻¹ * (L ^ (b₁ + b₂))⁻¹ := by
        rw [pow_add, pow_add, mul_inv, mul_inv]; ring

/-! ### Right-invariant cancellation (l.884–888) -/

/-- **The unbounded right translation cancels.** Let `d` be right invariant on
a group `G`, let `π : G → Y` be `1`-Lipschitz into a pseudometric space, and
let `F` be `K`-Lipschitz. Then `|F(π(εg)) - F(π(ε₀g))| ≤ K d(ε, ε₀)` for every
`g`, with no dependence on the size of `g`. -/
theorem right_invariant_cancel {G Y : Type*} [Group G] [PseudoMetricSpace Y]
    (dG : G → G → ℝ) (hright : ∀ x y g : G, dG (x * g) (y * g) = dG x y)
    (π : G → Y) (hπ : ∀ x y, dist (π x) (π y) ≤ dG x y)
    (F : Y → ℝ) (K : NNReal) (hF : LipschitzWith K F) (ε ε₀ g : G) :
    |F (π (ε * g)) - F (π (ε₀ * g))| ≤ K * dG ε ε₀ := by
  have h1 := hF.dist_le_mul (π (ε * g)) (π (ε₀ * g))
  rw [Real.dist_eq] at h1
  calc |F (π (ε * g)) - F (π (ε₀ * g))| ≤ K * dist (π (ε * g)) (π (ε₀ * g)) := h1
    _ ≤ K * dG (ε * g) (ε₀ * g) := mul_le_mul_of_nonneg_left (hπ _ _) K.coe_nonneg
    _ = K * dG ε ε₀ := by rw [hright]

end PolySzemeredi.TwoBaseFactor
