import Mathlib

/-!
# `gaps.tex`, Lemma 2.1 for two samples, and the sharp step-two upper bound

This file formalizes, unconditionally from Mathlib and with no external
interface, the necessity half of Theorem 1.1 of `gaps.tex`:

* Lemma 2.1 (`gaps.tex` l.153–188) for `h = 2`. Suppose every scalar relation
  has degree at most `A` at position `i`, and `D > A` is the total degree of
  `R_i` in a two-sample relation. Then the degree-`D` form `B` of `R_i` is
  divisible by `(uv)^{D-A} (u-v)^{D-A+1}`.
* The counting consequence (`gaps.tex` l.190–200, boxed formula l.113):
  `s₂ ≤ max(A, ⌊(3A-1)/2⌋)`.

## Conventions

* Positions are indexed by a finite type `ι`. The shifts are polynomials
  `Q j ∈ ℚ[X]` with `Q j (0) = 0`. Neither distinctness nor integrality is
  needed for this direction.
* A *scalar relation* is a family `S : ι → ℚ[X]` with
  `∑ j, S j (x + Q j (y)) = 0` for all `x y : ℚ`. Since `ℚ` is infinite this is
  the same as a polynomial identity in `ℚ[X,Y]`.
* A *two-sample relation* is a family `R : ι → ℚ[X][X]` of polynomials in
  `U₁, U₂`, encoded with **outer variable `U₂`** and **inner variable `U₁`**,
  such that `∑ j, R j (x₁ + Q j y₁, x₂ + Q j y₂) = 0` for all rationals.
* The monomial `U₁^a U₂^b` of `R` has coefficient `(R.coeff b).coeff a`.

The binary form statement is recorded in dehomogenized form. For a form `B`
homogeneous of degree `D`, divisibility by `(uv)^{D-A}(u-v)^{D-A+1}` is
equivalent to three conditions on `p(v) := B(1,v)`:
`X^{D-A} ∣ p`, `(X-1)^{D-A+1} ∣ p` and `natDegree p ≤ A`. The last condition is
`u^{D-A} ∣ B`.
-/

open Polynomial Finset

namespace PolySzemeredi.Gaps

/-! ### Basic definitions -/

/-- Evaluation of `R ∈ ℚ[U₁][U₂]` (outer variable `U₂`) at `(u₁, u₂)`. -/
noncomputable def ev2 (R : ℚ[X][X]) (u₁ u₂ : ℚ) : ℚ :=
  (R.map (evalRingHom u₁)).eval u₂

variable {ι : Type*} [Fintype ι]

/-- A scalar polynomial relation `∑_j S_j(X + Q_j(Y)) = 0`. -/
def IsScalarRel (Q S : ι → ℚ[X]) : Prop :=
  ∀ x y : ℚ, ∑ j, (S j).eval (x + (Q j).eval y) = 0

/-- A two-sample polynomial relation
`∑_j R_j(X₁ + Q_j(Y₁), X₂ + Q_j(Y₂)) = 0` (`gaps.tex` (1.1) with `h = 2`). -/
def IsTwoSampleRel (Q : ι → ℚ[X]) (R : ι → ℚ[X][X]) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℚ,
    ∑ j, ev2 (R j) (x₁ + (Q j).eval y₁) (x₂ + (Q j).eval y₂) = 0

/-- Scalar (algebraic) complexity at most `A` at position `i`: every scalar
relation has degree at most `A` at `i` (`gaps.tex`: `s₁ ≤ A`). -/
def ScalarDegLE (Q : ι → ℚ[X]) (i : ι) (A : ℕ) : Prop :=
  ∀ S : ι → ℚ[X], IsScalarRel Q S → (S i).natDegree ≤ A

/-- Total degree of `R ∈ ℚ[U₁][U₂]`. -/
noncomputable def tdeg (R : ℚ[X][X]) : ℕ :=
  R.support.sup fun b => b + (R.coeff b).natDegree

/-- The dehomogenized degree-`D` form `p(v) = B(1, v)`, where `B` is the
homogeneous part of degree `D` of `R`. -/
noncomputable def dehom (R : ℚ[X][X]) (D : ℕ) : ℚ[X] :=
  ∑ b ∈ range (D + 1), C ((R.coeff b).coeff (D - b)) * X ^ b

/-- The `U₂ ↦ U₁` diagonal `R(u, u)`. -/
noncomputable def diag (R : ℚ[X][X]) : ℚ[X] := R.eval X

/-- `R(·, U₂)` with the roles of the variables exchanged: the coefficient of
`U₁^a`, as a polynomial in `U₂`. -/
noncomputable def swapCoeff (R : ℚ[X][X]) (a : ℕ) : ℚ[X] :=
  ∑ m ∈ range (R.natDegree + 1), C ((R.coeff m).coeff a) * X ^ m

/-! ### Evaluation lemmas -/

lemma ev2_eq (R : ℚ[X][X]) (u₁ u₂ : ℚ) : ev2 R u₁ u₂ = (R.eval (C u₂)).eval u₁ := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [ev2, Polynomial.map_add, eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    simp [ev2, eval_monomial]

lemma diag_eval (R : ℚ[X][X]) (u : ℚ) : (diag R).eval u = ev2 R u u := by
  rw [ev2_eq]
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [diag, eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    simp [diag, eval_monomial]

lemma swapCoeff_coeff (R : ℚ[X][X]) (a m : ℕ) :
    (swapCoeff R a).coeff m = (R.coeff m).coeff a := by
  simp only [swapCoeff, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm
    have : R.natDegree < m := by simpa [Nat.lt_succ_iff] using hm
    simp [coeff_eq_zero_of_natDegree_lt this]

lemma coeff_eval_C (R : ℚ[X][X]) (c : ℚ) (a : ℕ) :
    (R.eval (C c)).coeff a = (swapCoeff R a).eval c := by
  rw [eval_eq_sum_range, swapCoeff, finset_sum_coeff, eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← C_pow, coeff_mul_C]
  simp

/-! ### The three specializations -/

variable {Q : ι → ℚ[X]} {R : ι → ℚ[X][X]}

/-- Setting `Y₂ = 0` and extracting `X₂^m`: the coefficients of `U₂^m` form a
scalar relation. -/
lemma coeff_isScalarRel (hQ0 : ∀ j, (Q j).eval 0 = 0) (hR : IsTwoSampleRel Q R)
    (m : ℕ) : IsScalarRel Q fun j => (R j).coeff m := by
  intro x y
  have hP : (∑ j, (R j).map (evalRingHom (x + (Q j).eval y))) = 0 := by
    apply Polynomial.funext
    intro t
    have h := hR x y t 0
    simp only [ev2, hQ0, add_zero] at h
    simpa [eval_finset_sum] using h
  have h := congrArg (fun p => p.coeff m) hP
  simpa [finset_sum_coeff, coeff_map] using h

/-- Setting `Y₁ = 0` and extracting `X₁^a`: the coefficients of `U₁^a` form a
scalar relation. -/
lemma swapCoeff_isScalarRel (hQ0 : ∀ j, (Q j).eval 0 = 0) (hR : IsTwoSampleRel Q R)
    (a : ℕ) : IsScalarRel Q fun j => swapCoeff (R j) a := by
  intro x y
  have hP : (∑ j, (R j).eval (C (x + (Q j).eval y))) = 0 := by
    apply Polynomial.funext
    intro t
    have h := hR t 0 x y
    simp only [hQ0, add_zero, ev2_eq] at h
    simpa [eval_finset_sum] using h
  have h : (∑ j, (R j).eval (C (x + (Q j).eval y))).coeff a = 0 := by rw [hP, coeff_zero]
  rw [finset_sum_coeff] at h
  simp only [coeff_eval_C] at h
  exact h

/-- Setting `z₂ = z₁`: the diagonals form a scalar relation. -/
lemma diag_isScalarRel (hR : IsTwoSampleRel Q R) :
    IsScalarRel Q fun j => diag (R j) := by
  intro x y
  simpa [diag_eval] using hR x y x y

/-! ### Differentiating in the second sample -/

lemma iterate_derivative_comp_X_add_C (p : ℚ[X]) (c : ℚ) (r : ℕ) :
    derivative^[r] (p.comp (X + C c)) = (derivative^[r] p).comp (X + C c) := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_comp]
    simp [ih]

/-- `∂_{X₂}^r` applied to a two-sample relation. -/
lemma deriv_x₂ (hR : IsTwoSampleRel Q R) (r : ℕ) (x₁ y₁ x₂ y₂ : ℚ) :
    ∑ j, ev2 (derivative^[r] (R j)) (x₁ + (Q j).eval y₁) (x₂ + (Q j).eval y₂) = 0 := by
  set g : ι → ℚ[X] := fun j => (R j).map (evalRingHom (x₁ + (Q j).eval y₁)) with hg
  have hP : (∑ j, (g j).comp (X + C ((Q j).eval y₂))) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [eval_finset_sum, eval_comp, hg, ev2] using hR x₁ y₁ t y₂
  have h := congrArg (fun p => (derivative^[r] p).eval x₂) hP
  simp only [iterate_derivative_sum, iterate_derivative_comp_X_add_C, eval_finset_sum,
    eval_comp, eval_add, eval_X, eval_C, hg, iterate_derivative_map] at h
  simpa [ev2] using h

/-- `∂_{Y₂} ∂_{X₂}^r` applied to a two-sample relation. -/
lemma deriv_y₂ (hR : IsTwoSampleRel Q R) (r : ℕ) (x₁ y₁ x₂ y₂ : ℚ) :
    ∑ j, (derivative (Q j)).eval y₂ *
      ev2 (derivative^[r + 1] (R j)) (x₁ + (Q j).eval y₁) (x₂ + (Q j).eval y₂) = 0 := by
  set h : ι → ℚ[X] := fun j => (derivative^[r] (R j)).map (evalRingHom (x₁ + (Q j).eval y₁))
    with hh
  have hP : (∑ j, (h j).comp (C x₂ + Q j)) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [eval_finset_sum, eval_comp, hh, ev2] using deriv_x₂ hR r x₁ y₁ x₂ t
  have e := congrArg (fun p => (derivative p).eval y₂) hP
  simp only [derivative_sum, derivative_comp, eval_finset_sum, eval_mul, eval_comp,
    derivative_add, derivative_C, zero_add, eval_add, eval_C, hh, derivative_map] at e
  simpa [ev2, Function.iterate_succ_apply'] using e

/-! ### Antiderivatives -/

lemma exists_antideriv (f : ℚ[X]) :
    ∃ F : ℚ[X], derivative F = f ∧ F.coeff 0 = 0 ∧
      ∀ n, F.coeff (n + 1) = f.coeff n / (n + 1) := by
  refine ⟨∑ n ∈ range (f.natDegree + 1), C (f.coeff n / (n + 1)) * X ^ (n + 1), ?_, ?_, ?_⟩
  · rw [derivative_sum]
    conv_rhs => rw [f.as_sum_range_C_mul_X_pow]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [derivative_C_mul_X_pow]
    congr 2
    push_cast
    field_simp
  · simp [finset_sum_coeff]
  · intro n
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, add_left_inj]
    rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn
      have : f.natDegree < n := by simpa [Nat.lt_succ_iff] using hn
      simp [coeff_eq_zero_of_natDegree_lt this]

/-- The integration step of `gaps.tex` l.179–183. If `∑ f_j(P_j)` and
`∑ Q_j' f_j(P_j)` both vanish, then the primitives form a scalar relation. -/
lemma antideriv_isScalarRel (hQ0 : ∀ j, (Q j).eval 0 = 0) (f F : ι → ℚ[X])
    (hF : ∀ j, derivative (F j) = f j) (hF0 : ∀ j, (F j).coeff 0 = 0)
    (h₁ : ∀ x y : ℚ, ∑ j, (f j).eval (x + (Q j).eval y) = 0)
    (h₂ : ∀ x y : ℚ, ∑ j, (derivative (Q j)).eval y * (f j).eval (x + (Q j).eval y) = 0) :
    IsScalarRel Q F := by
  intro x y
  -- constancy in `x`
  have hΦ : derivative (∑ j, (F j).comp (X + C ((Q j).eval y))) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [derivative_sum, derivative_comp, hF, eval_finset_sum, eval_comp] using h₁ t y
  have e₁ := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hΦ)
  have ex : (∑ j, (F j).comp (X + C ((Q j).eval y))).eval x =
      (∑ j, (F j).comp (X + C ((Q j).eval y))).eval 0 := by
    rw [e₁, eval_C, eval_C]
  -- constancy in `y`
  have hΨ : derivative (∑ j, (F j).comp (Q j)) = 0 := by
    apply Polynomial.funext
    intro t
    simpa [derivative_sum, derivative_comp, hF, eval_finset_sum, eval_comp] using h₂ 0 t
  have e₂ := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hΨ)
  have ey : (∑ j, (F j).comp (Q j)).eval y = (∑ j, (F j).comp (Q j)).eval 0 := by
    rw [e₂, eval_C, eval_C]
  have hF0' : ∀ j, (F j).eval 0 = 0 := fun j => by rw [← coeff_zero_eq_eval_zero]; exact hF0 j
  simp only [eval_finset_sum, eval_comp, eval_add, eval_X, eval_C, zero_add, hQ0, hF0',
    Finset.sum_const_zero] at ex ey
  exact ex.trans ey

/-! ### Total degree and the leading form -/

lemma coeff_coeff_eq_zero_of_tdeg_lt (R : ℚ[X][X]) {a b : ℕ} (h : tdeg R < a + b) :
    (R.coeff b).coeff a = 0 := by
  by_cases hb : R.coeff b = 0
  · simp [hb]
  · have hle : b + (R.coeff b).natDegree ≤ tdeg R :=
      Finset.le_sup (f := fun b => b + (R.coeff b).natDegree) (mem_support_iff.mpr hb)
    exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma exists_tdeg_attained {R : ℚ[X][X]} (hR : R ≠ 0) :
    ∃ b, R.coeff b ≠ 0 ∧ b + (R.coeff b).natDegree = tdeg R := by
  obtain ⟨b, hb, hsup⟩ := Finset.exists_mem_eq_sup R.support (support_nonempty.mpr hR)
    (fun b => b + (R.coeff b).natDegree)
  exact ⟨b, mem_support_iff.mp hb, hsup.symm⟩

lemma dehom_coeff (R : ℚ[X][X]) (D b : ℕ) :
    (dehom R D).coeff b = if b ≤ D then (R.coeff b).coeff (D - b) else 0 := by
  simp only [dehom, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with hb
  · rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · refine Finset.sum_eq_zero fun c hc => ?_
    have : c ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    simp [show b ≠ c by omega]

/-- Coefficients of the diagonal: `[u^n] R(u,u) = ∑_{m ≤ n} [U₁^{n-m} U₂^m] R`. -/
lemma diag_coeff (R : ℚ[X][X]) (n : ℕ) :
    (diag R).coeff n = ∑ m ∈ range (n + 1), (R.coeff m).coeff (n - m) := by
  rw [diag, eval_eq_sum_range, finset_sum_coeff]
  simp only [coeff_mul_X_pow']
  set N := max (R.natDegree + 1) (n + 1)
  have h1 : ∑ m ∈ range (R.natDegree + 1),
      (if m ≤ n then (R.coeff m).coeff (n - m) else 0) =
      ∑ m ∈ range N, (if m ≤ n then (R.coeff m).coeff (n - m) else 0) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) ?_
    intro m _ hm
    have : R.natDegree < m := by simpa [Nat.lt_succ_iff] using hm
    simp [coeff_eq_zero_of_natDegree_lt this]
  have h2 : ∑ m ∈ range (n + 1), (R.coeff m).coeff (n - m) =
      ∑ m ∈ range N, (if m ≤ n then (R.coeff m).coeff (n - m) else 0) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    · intro m _ hm
      have : ¬ m ≤ n := by simpa [Nat.lt_succ_iff] using hm
      simp [this]
  rw [h1, h2]

/-- The key bridge: `[u^{D-r}] (∂_{U₂}^r R)(u,u) = p^{(r)}(1)` with `p = dehom R D`. -/
lemma diag_iterate_coeff_eq (R : ℚ[X][X]) {D r : ℕ} (hr : r ≤ D) :
    (diag (derivative^[r] R)).coeff (D - r) = (derivative^[r] (dehom R D)).eval 1 := by
  have hL : (diag (derivative^[r] R)).coeff (D - r) = ∑ m ∈ range (D - r + 1),
      ((r + m).descFactorial r : ℚ) * (R.coeff (r + m)).coeff (D - (r + m)) := by
    rw [diag_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_iterate_derivative, nsmul_eq_mul, coeff_natCast_mul, add_comm m r,
      show D - r - m = D - (r + m) by omega]
  have hR : (derivative^[r] (dehom R D)).eval 1 =
      ∑ b ∈ range (D + 1), (b.descFactorial r : ℚ) * (R.coeff b).coeff (D - b) := by
    rw [dehom, iterate_derivative_sum, eval_finset_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    ring
  rw [hL, hR, show D + 1 = r + (D - r + 1) by omega, Finset.sum_range_add _ r (D - r + 1)]
  have hlow : ∑ b ∈ range r, (b.descFactorial r : ℚ) * (R.coeff b).coeff (D - b) = 0 :=
    Finset.sum_eq_zero fun b hb => by
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hb)]
  rw [hlow, zero_add]

/-! ### Lemma 2.1 of `gaps.tex` for two samples -/

variable {i : ι} {A : ℕ}

/-- The two vanishing families that drive Lemma 2.1: for `r ≤ D - A`,
`[u^{D-r}] (∂_{U₂}^r R_i)(u,u) = 0`. -/
lemma diag_iterate_coeff_vanish (hQ0 : ∀ j, (Q j).eval 0 = 0) (hA : ScalarDegLE Q i A)
    (hR : IsTwoSampleRel Q R) (r n : ℕ) (hn : A ≤ n) (hn' : r = 0 → A < n) :
    (diag (derivative^[r] (R i))).coeff n = 0 := by
  rcases r with _ | r
  · -- `r = 0`: the diagonal itself is a scalar relation
    have hdeg := hA _ (diag_isScalarRel hR)
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (hn' rfl))
  · -- `r ≥ 1`: integrate `∂_{U₂}^{r}` once
    set f : ι → ℚ[X] := fun j => diag (derivative^[r + 1] (R j)) with hf
    have h₁ : ∀ x y : ℚ, ∑ j, (f j).eval (x + (Q j).eval y) = 0 := fun x y => by
      simpa [hf, diag_eval] using deriv_x₂ hR (r + 1) x y x y
    have h₂ : ∀ x y : ℚ,
        ∑ j, (derivative (Q j)).eval y * (f j).eval (x + (Q j).eval y) = 0 := fun x y => by
      simpa [hf, diag_eval] using deriv_y₂ hR r x y x y
    choose F hFd hF0 hFc using fun j => exists_antideriv (f j)
    have hrel := antideriv_isScalarRel hQ0 f F hFd hF0 h₁ h₂
    have hdeg : (F i).natDegree ≤ A := hA F hrel
    have hz : (F i).coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hFc] at hz
    have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
    simpa [hf, hne] using hz

/-- **`gaps.tex` Lemma 2.1, `h = 2`.** Let every scalar relation have degree at
most `A` at `i`. Let `D > A` be the total degree of `R_i` in a two-sample
relation, and `p(v) = B(1,v)` the dehomogenized degree-`D` form. Then `p ≠ 0`,
`v^{D-A} ∣ p`, `(v-1)^{D-A+1} ∣ p` and `deg p ≤ A`. Equivalently,
`(uv)^{D-A}(u-v)^{D-A+1} ∣ B`, i.e. `B ∈ 𝓘_{A,D}` of `gaps.tex` (1.2). -/
theorem leading_form_mem_ideal (hQ0 : ∀ j, (Q j).eval 0 = 0) (hA : ScalarDegLE Q i A)
    (hR : IsTwoSampleRel Q R) (hD : A < tdeg (R i)) :
    dehom (R i) (tdeg (R i)) ≠ 0 ∧
    X ^ (tdeg (R i) - A) ∣ dehom (R i) (tdeg (R i)) ∧
    (X - C 1) ^ (tdeg (R i) - A + 1) ∣ dehom (R i) (tdeg (R i)) ∧
    (dehom (R i) (tdeg (R i))).natDegree ≤ A := by
  set D := tdeg (R i) with hDdef
  set p := dehom (R i) D with hp
  -- `p ≠ 0`: the leading coefficient of a top-degree `U₂`-coefficient survives
  have hRi : R i ≠ 0 := by
    rintro h0
    simp [hDdef, h0, tdeg] at hD
  have hp0 : p ≠ 0 := by
    obtain ⟨b, hb, hbD⟩ := exists_tdeg_attained hRi
    intro h0
    have hc := congrArg (fun q => q.coeff b) h0
    simp only [hp, dehom_coeff, coeff_zero] at hc
    rw [if_pos (by omega), show D - b = (R i |>.coeff b).natDegree by omega] at hc
    exact hb (leadingCoeff_eq_zero.mp hc)
  -- degree in `U₁` is at most `A`
  have hU₁ : ∀ b, ((R i).coeff b).natDegree ≤ A := fun b => hA _ (coeff_isScalarRel hQ0 hR b)
  -- degree in `U₂` is at most `A`
  have hU₂ : ∀ a b, A < b → ((R i).coeff b).coeff a = 0 := fun a b hb => by
    rw [← swapCoeff_coeff]
    exact coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hA _ (swapCoeff_isScalarRel hQ0 hR a)) hb)
  refine ⟨hp0, ?_, ?_, ?_⟩
  · rw [X_pow_dvd_iff]
    intro b hb
    rw [hp, dehom_coeff]
    split_ifs
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hU₁ b) (by omega))
    · rfl
  · rw [← le_rootMultiplicity_iff hp0, Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative hp0 fun r hr => ?_
    rw [IsRoot, hp, ← diag_iterate_coeff_eq (R i) (by omega : r ≤ D)]
    exact diag_iterate_coeff_vanish hQ0 hA hR r (D - r) (by omega) (fun h => by omega)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro b hb
    rw [hp, dehom_coeff]
    split_ifs
    · exact hU₂ _ _ (by exact_mod_cast hb)
    · rfl

/-- **Sharp step-two upper bound** (`gaps.tex` Theorem 1.1, upper half of the
boxed formula). If the scalar complexity at `i` is at most `A`, every
two-sample relation has total degree at most `max(A, ⌊(3A-1)/2⌋)` at `i`. -/
theorem two_sample_degree_le (hQ0 : ∀ j, (Q j).eval 0 = 0) (hA : ScalarDegLE Q i A)
    (hR : IsTwoSampleRel Q R) : tdeg (R i) ≤ max A ((3 * A - 1) / 2) := by
  by_contra hcon
  have hD : A < tdeg (R i) := by omega
  obtain ⟨hp0, h1, h2, h3⟩ := leading_form_mem_ideal hQ0 hA hR hD
  set D := tdeg (R i)
  have hcop : IsCoprime ((X : ℚ[X]) ^ (D - A)) ((X - C 1) ^ (D - A + 1)) := by
    refine IsCoprime.pow ?_
    exact ⟨1, -1, by rw [map_one]; ring⟩
  have hdvd := hcop.mul_dvd h1 h2
  have hdeg := natDegree_le_of_dvd hdvd hp0
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero 1)),
    natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  omega

end PolySzemeredi.Gaps
