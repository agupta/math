import Mathlib
import PolySzemeredi.Interfaces

/-!
# `templates.tex` §8: the energy iteration and its scale bookkeeping

This file formalizes, unconditionally, the elementary steps of §8 ("The
iteration", l.1089–1166):

* **Energy invariants** (l.1096–1103). If `f` is `0/1`-valued of mean `α`,
  `0 ≤ b ≤ 1`, and `𝔼(f-b)² ≤ α - α²`, then `𝔼 b ≥ 𝔼 fb ≥ α²/2`
  (`energy_invariants`).
* **Eligible mass** (l.1103–1104). Cells whose mean model is at least
  `ξ = δ²/4` have total proportion `≥ δ²/4` (`eligible_mass`).
* **Clipping** (l.1131–1134). `b ↦ min(1, max(0, b + τψ))` lowers the mean
  squared error on a cell by `τ²` when `𝔼_I (f-b)ψ ≥ τ` and `|ψ| ≤ 1`
  (`clip_sq_le`, `energy_drop`).
* **Global drop and number of rounds** (l.1134–1137). The global error drops
  by `δ²τ³/4` per round, so there are fewer than `J = ⌈8/(δ²τ³)⌉` rounds
  (`global_drop`, `rounds_lt`).
* **Scale recursion** (l.1155–1166). From `u' ≤ 2Gu` and `v' ≥ v/G - Gu`,
  `log N ≥ (4G)^{3J+3} log B` keeps `v_i ≥ G u_i` for all `i ≤ J`
  (`scale_recursion`).

* **The `E_i` tower closes at `E_5`** (l.205–212, 1163–1166). If `J`,
  `log G` and `B` are `≤ E_3` (exponent `C`), then
  `(4G)^{3J+3} log B ≤ E_4` with exponent `C + 4` (`threshold_le_E4`), so
  `N ≥ E_5` suffices for all rounds (`all_rounds_performable`).

It also formalizes the parameter check of Lemma 7.1 (l.1000–1010): that
Kravitz–Kuca–Leng Theorem 1.6 applies with the growing coefficient bound
`V = ⌈C_Q P^{d-1} T^d⌉` (`kkl_upper_length`). The consumer
`kkl_box_bound_uniform_in_P` shows that the KKL constants are chosen
**before** `P`, `q`, `T`, `H`, so the loss is uniform in `P`.

Not formalized: the nilsequence content (Theorem 5.1, the inverse theorem,
Lemma 7.1's Cauchy–Schwarz and cell decomposition), and hence Theorem 1.1
itself. See `FORMALIZATION.md`.
-/

open Finset BigOperators Real

namespace PolySzemeredi.Iteration

/-! ### Averages over a finite set -/

section Avg

variable {X : Type*}

/-- The average `𝔼_{x∈s} g(x)`. -/
noncomputable def avg (s : Finset X) (g : X → ℝ) : ℝ := (∑ x ∈ s, g x) / s.card

lemma avg_add (s : Finset X) (g h : X → ℝ) : avg s (fun x => g x + h x) = avg s g + avg s h := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub (s : Finset X) (g h : X → ℝ) : avg s (fun x => g x - h x) = avg s g - avg s h := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_const_mul (s : Finset X) (c : ℝ) (g : X → ℝ) :
    avg s (fun x => c * g x) = c * avg s g := by
  simp [avg, ← mul_sum, mul_div_assoc]

lemma avg_mono (s : Finset X) {g h : X → ℝ} (hgh : ∀ x ∈ s, g x ≤ h x) : avg s g ≤ avg s h :=
  div_le_div_of_nonneg_right (sum_le_sum hgh) (Nat.cast_nonneg _)

lemma avg_const (s : Finset X) (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [avg, sum_const, nsmul_eq_mul]; field_simp

lemma avg_le_const (s : Finset X) (hs : s.Nonempty) {g : X → ℝ} {c : ℝ}
    (h : ∀ x ∈ s, g x ≤ c) : avg s g ≤ c :=
  (avg_mono s h).trans_eq (avg_const s hs c)

end Avg

/-! ### Energy invariants (l.1096–1104) -/

section Energy

variable {X : Type*}

/-- `𝔼 b ≥ 𝔼 fb ≥ α²/2` from `𝔼(f-b)² ≤ α - α²` (`templates.tex` l.1099–1101). -/
theorem energy_invariants (s : Finset X) (f b : X → ℝ) (α : ℝ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) (hb0 : ∀ x ∈ s, 0 ≤ b x)
    (hα : avg s f = α) (herr : avg s (fun x => (f x - b x) ^ 2) ≤ α - α ^ 2) :
    α ^ 2 / 2 ≤ avg s (fun x => f x * b x) ∧ avg s (fun x => f x * b x) ≤ avg s b := by
  have hsq : ∀ x ∈ s, (f x - b x) ^ 2 = f x - 2 * (f x * b x) + b x ^ 2 := by
    intro x hx
    rcases hf x hx with h | h <;> rw [h] <;> ring
  have hexp : avg s (fun x => (f x - b x) ^ 2) =
      avg s f - 2 * avg s (fun x => f x * b x) + avg s (fun x => b x ^ 2) := by
    rw [← avg_const_mul, ← avg_sub, ← avg_add]
    unfold avg; congr 1; exact sum_congr rfl hsq
  have hb2 : 0 ≤ avg s (fun x => b x ^ 2) :=
    div_nonneg (sum_nonneg fun x _ => sq_nonneg _) (Nat.cast_nonneg _)
  refine ⟨by nlinarith, avg_mono s fun x hx => ?_⟩
  rcases hf x hx with h | h <;> rw [h]
  · simpa using hb0 x hx
  · simp

/-- Cells whose mean is at least `ξ` carry total weight at least `ξ`, if the
weighted mean is at least `2ξ` and all cell means are at most `1`
(`templates.tex` l.1103–1104, with `ξ = δ²/4` and `𝔼 b ≥ α²/2 ≥ δ²/2`). -/
theorem eligible_mass {ι : Type*} (c : Finset ι) (w m : ι → ℝ) (ξ : ℝ)
    (hw0 : ∀ i ∈ c, 0 ≤ w i) (hw1 : ∑ i ∈ c, w i = 1) (hm1 : ∀ i ∈ c, m i ≤ 1)
    (hmean : 2 * ξ ≤ ∑ i ∈ c, w i * m i) :
    ξ ≤ ∑ i ∈ c.filter (fun i => ξ ≤ m i), w i := by
  classical
  rcases le_or_gt ξ 0 with hξ0 | hξpos
  · exact hξ0.trans (sum_nonneg fun i hi => hw0 i (mem_filter.mp hi).1)
  have hsplit := sum_filter_add_sum_filter_not c (fun i => ξ ≤ m i) (fun i => w i * m i)
  have h1 : ∑ i ∈ c.filter (fun i => ξ ≤ m i), w i * m i ≤
      ∑ i ∈ c.filter (fun i => ξ ≤ m i), w i :=
    sum_le_sum fun i hi => by
      have hi' := (mem_filter.mp hi).1
      nlinarith [hw0 i hi', hm1 i hi']
  have h2 : ∑ i ∈ c.filter (fun i => ¬ ξ ≤ m i), w i * m i ≤
      ∑ i ∈ c.filter (fun i => ¬ ξ ≤ m i), w i * ξ :=
    sum_le_sum fun i hi => by
      have hi' := mem_filter.mp hi
      exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hi'.2)) (hw0 i hi'.1)
  have h3 : ∑ i ∈ c.filter (fun i => ¬ ξ ≤ m i), w i * ξ ≤ ξ := by
    rw [← sum_mul]
    have hle : ∑ i ∈ c.filter (fun i => ¬ ξ ≤ m i), w i ≤ 1 := by
      rw [← hw1]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hw0 i hi
    nlinarith
  linarith

/-- The clipped model: `min(1, max(0, y))`. -/
noncomputable def clip (y : ℝ) : ℝ := min 1 (max 0 y)

/-- Clipping can only improve the approximation of a `[0,1]`-valued target
(`templates.tex` l.1132–1133). -/
theorem clip_sq_le {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (y : ℝ) :
    (f - clip y) ^ 2 ≤ (f - y) ^ 2 := by
  unfold clip
  rcases le_total y 0 with hy | hy
  · rw [max_eq_left hy, min_eq_right zero_le_one]; nlinarith
  · rw [max_eq_right hy]
    rcases le_total y 1 with hy1 | hy1
    · rw [min_eq_right hy1]
    · rw [min_eq_left hy1]; nlinarith

/-- **Energy drop on a successful cell** (`templates.tex` l.1131–1134). If
`𝔼_I (f-b)ψ ≥ τ ≥ 0` with `|ψ| ≤ 1` and `0 ≤ f ≤ 1`, the clipped update lowers
the mean squared error by at least `τ²`. -/
theorem energy_drop (I : Finset X) (f b ψ : X → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hf0 : ∀ x ∈ I, 0 ≤ f x) (hf1 : ∀ x ∈ I, f x ≤ 1) (hψ : ∀ x ∈ I, |ψ x| ≤ 1)
    (hI : I.Nonempty) (hcorr : τ ≤ avg I (fun x => (f x - b x) * ψ x)) :
    avg I (fun x => (f x - clip (b x + τ * ψ x)) ^ 2) ≤
      avg I (fun x => (f x - b x) ^ 2) - τ ^ 2 := by
  have hpt : ∀ x ∈ I, (f x - clip (b x + τ * ψ x)) ^ 2 ≤
      (f x - b x) ^ 2 - 2 * τ * ((f x - b x) * ψ x) + τ ^ 2 := by
    intro x hx
    refine (clip_sq_le (hf0 x hx) (hf1 x hx) _).trans ?_
    have hψ2 : ψ x ^ 2 ≤ 1 := by
      have := hψ x hx
      rw [← sq_abs]; nlinarith [abs_nonneg (ψ x)]
    nlinarith [sq_nonneg τ]
  refine (avg_mono I hpt).trans ?_
  rw [avg_add, avg_sub, avg_const I hI]
  have : avg I (fun x => 2 * τ * ((f x - b x) * ψ x)) =
      2 * τ * avg I (fun x => (f x - b x) * ψ x) := avg_const_mul I _ _
  rw [this]
  nlinarith

/-- **Global drop** (`templates.tex` l.1134–1136). If the error decreases on
every cell, and by at least `τ²` on cells of total weight at least `δ²τ/4`,
then the weighted error decreases by at least `δ²τ³/4`. -/
theorem global_drop {ι : Type*} (c : Finset ι) (S : Finset ι) (hS : S ⊆ c)
    (w e e' : ι → ℝ) (δ τ : ℝ) (hw0 : ∀ i ∈ c, 0 ≤ w i)
    (hmono : ∀ i ∈ c, e' i ≤ e i) (hdrop : ∀ i ∈ S, e' i ≤ e i - τ ^ 2)
    (hmass : δ ^ 2 * τ / 4 ≤ ∑ i ∈ S, w i) :
    ∑ i ∈ c, w i * e' i ≤ ∑ i ∈ c, w i * e i - δ ^ 2 * τ ^ 3 / 4 := by
  classical
  have key : ∑ i ∈ c, w i * e' i ≤ ∑ i ∈ c, (w i * e i - (if i ∈ S then w i * τ ^ 2 else 0)) :=
    sum_le_sum fun i hi => by
      split_ifs with hiS
      · nlinarith [hdrop i hiS, hw0 i hi]
      · simpa using mul_le_mul_of_nonneg_left (hmono i hi) (hw0 i hi)
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hS,
    ← sum_mul] at key
  nlinarith [sq_nonneg τ]

/-- **Number of rounds** (`templates.tex` l.1136–1137). A nonnegative error,
initially at most `1/4`, that drops by `c > 0` in each of `n` rounds satisfies
`n·c ≤ 1/4`. -/
theorem rounds_bound (e : ℕ → ℝ) (c : ℝ) (n : ℕ) (h0 : e 0 ≤ 1 / 4)
    (hnn : 0 ≤ e n) (hstep : ∀ i < n, e (i + 1) ≤ e i - c) : n * c ≤ 1 / 4 := by
  have : ∀ i ≤ n, e i ≤ e 0 - i * c := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have := hstep i (by omega)
      have := ih (by omega)
      push_cast; linarith
  linarith [this n le_rfl]

/-- With `c = δ²τ³/4` there are fewer than `J = ⌈8/(δ²τ³)⌉` rounds. -/
theorem rounds_lt (e : ℕ → ℝ) (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ) (n : ℕ)
    (h0 : e 0 ≤ 1 / 4) (hnn : 0 ≤ e n)
    (hstep : ∀ i < n, e (i + 1) ≤ e i - δ ^ 2 * τ ^ 3 / 4) :
    n < ⌈8 / (δ ^ 2 * τ ^ 3)⌉₊ := by
  have hc : 0 < δ ^ 2 * τ ^ 3 := by positivity
  have hb := rounds_bound e _ n h0 hnn hstep
  have hn : (n : ℝ) ≤ 1 / (δ ^ 2 * τ ^ 3) := by
    rw [le_div_iff₀ hc]; nlinarith
  have hlt : (n : ℝ) < 8 / (δ ^ 2 * τ ^ 3) := by
    refine lt_of_le_of_lt hn ?_
    rw [div_lt_div_iff_of_pos_right hc]; norm_num
  exact_mod_cast lt_of_lt_of_le hlt (Nat.le_ceil _)

/-- Initial error: `𝔼(f - α)² = α - α²` for a `0/1` function of mean `α`
(`templates.tex` l.1096–1099, "initially use one cell and the constant `α`"),
and `α - α² ≤ 1/4`. -/
theorem initial_error (s : Finset X) (hs : s.Nonempty) (f : X → ℝ) (α : ℝ)
    (hf : ∀ x ∈ s, f x = 0 ∨ f x = 1) (hα : avg s f = α) :
    avg s (fun x => (f x - α) ^ 2) = α - α ^ 2 ∧ α - α ^ 2 ≤ 1 / 4 := by
  refine ⟨?_, by nlinarith [sq_nonneg (α - 1 / 2)]⟩
  have hsq : ∀ x ∈ s, (f x - α) ^ 2 = (1 - 2 * α) * f x + α ^ 2 := by
    intro x hx; rcases hf x hx with h | h <;> rw [h] <;> ring
  have : avg s (fun x => (f x - α) ^ 2) = avg s (fun x => (1 - 2 * α) * f x + α ^ 2) := by
    unfold avg; congr 1; exact sum_congr rfl hsq
  rw [this, avg_add, avg_const_mul, avg_const s hs, hα]; ring

end Energy

/-! ### Scale bookkeeping (l.1146–1166) -/

/-- `∑_{j<i} r^j ≤ r^i` for `r ≥ 2`. -/
lemma geomSum_le_pow (r : ℝ) (hr : 2 ≤ r) (i : ℕ) : ∑ j ∈ range i, r ^ j ≤ r ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ r ^ i := by positivity
    nlinarith

/-- **Scale recursion** (`templates.tex` l.1155–1166). Put `u = log(Bp)` and
`v = log H`. Each subdivision can be performed when `v ≥ G u`, and then
`u' ≤ 2Gu`, `v' ≥ v/G - Gu`. If `log N ≥ (4G)^{3J+3} log B`, then
`v_i ≥ G u_i` for every `i ≤ J`, so all `J` rounds can be performed. -/
theorem scale_recursion (G logB logN : ℝ) (J : ℕ) (hG : 1 ≤ G) (hB : 0 ≤ logB)
    (u v : ℕ → ℝ) (hu0 : u 0 = logB) (hv0 : v 0 = logN)
    (hstep : ∀ i, G * u i ≤ v i → u (i + 1) ≤ 2 * G * u i ∧ v i / G - G * u i ≤ v (i + 1))
    (hN : (4 * G) ^ (3 * J + 3) * logB ≤ logN) :
    ∀ i ≤ J, G * u i ≤ v i := by
  have hG0 : 0 < G := by linarith
  -- invariants
  have inv : ∀ i ≤ J, u i ≤ (2 * G) ^ i * logB ∧
      logN - G ^ 2 * logB * ∑ j ∈ range i, (2 * G ^ 2) ^ j ≤ G ^ i * v i ∧ G * u i ≤ v i := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨by simp [hu0], by simp [hv0], ?_⟩
      rw [hu0, hv0]
      have h1 : G * logB ≤ (4 * G) ^ (3 * J + 3) * logB := by
        apply mul_le_mul_of_nonneg_right _ hB
        calc G ≤ 4 * G := by linarith
          _ = (4 * G) ^ 1 := (pow_one _).symm
          _ ≤ (4 * G) ^ (3 * J + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    | succ i ih =>
      obtain ⟨hu, hv, hgood⟩ := ih (by omega)
      obtain ⟨hu', hv'⟩ := hstep i hgood
      have hui : 0 ≤ u i ∨ u i < 0 := le_or_gt 0 (u i)
      have hu1 : u (i + 1) ≤ (2 * G) ^ (i + 1) * logB := by
        rcases hui with h | h
        · calc u (i + 1) ≤ 2 * G * u i := hu'
            _ ≤ 2 * G * ((2 * G) ^ i * logB) := by
                apply mul_le_mul_of_nonneg_left hu; positivity
            _ = (2 * G) ^ (i + 1) * logB := by ring
        · have : 2 * G * u i ≤ 0 := by nlinarith
          have : 0 ≤ (2 * G) ^ (i + 1) * logB := by positivity
          linarith
      have hv1 : logN - G ^ 2 * logB * ∑ j ∈ range (i + 1), (2 * G ^ 2) ^ j ≤
          G ^ (i + 1) * v (i + 1) := by
        -- `G^{i+1} v_{i+1} ≥ G^i v_i - G^{i+2} u_i ≥ G^i v_i - G^2 (2G^2)^i log B`
        have e1 : G ^ (i + 1) * (v i / G - G * u i) = G ^ i * v i - G ^ (i + 2) * u i := by
          field_simp; ring
        have e2 : G ^ (i + 2) * u i ≤ G ^ 2 * logB * (2 * G ^ 2) ^ i := by
          calc G ^ (i + 2) * u i ≤ G ^ (i + 2) * ((2 * G) ^ i * logB) := by
                apply mul_le_mul_of_nonneg_left hu; positivity
            _ = G ^ 2 * logB * (2 * G ^ 2) ^ i := by ring
        have e3 : G ^ (i + 1) * (v i / G - G * u i) ≤ G ^ (i + 1) * v (i + 1) :=
          mul_le_mul_of_nonneg_left hv' (by positivity)
        rw [sum_range_succ]
        nlinarith
      refine ⟨hu1, hv1, ?_⟩
      -- need `G u_{i+1} ≤ v_{i+1}`; multiply by `G^{i+1}`
      have hr : (2 : ℝ) ≤ 2 * G ^ 2 := by nlinarith
      have hsum := geomSum_le_pow (2 * G ^ 2) hr (i + 1)
      have hpow : (2 * G ^ 2) ^ (i + 2) ≤ (4 * G) ^ (3 * J + 3) := by
        calc (2 * G ^ 2) ^ (i + 2) ≤ ((4 * G) ^ 2) ^ (i + 2) := by
              apply pow_le_pow_left₀ (by positivity); nlinarith
          _ = (4 * G) ^ (2 * (i + 2)) := by rw [← pow_mul]
          _ ≤ (4 * G) ^ (3 * J + 3) := pow_le_pow_right₀ (by linarith) (by omega)
      have key : G ^ (i + 1) * (G * u (i + 1)) ≤ G ^ (i + 1) * v (i + 1) := by
        have a1 : G ^ (i + 1) * (G * u (i + 1)) ≤ G ^ (i + 2) * ((2 * G) ^ (i + 1) * logB) := by
          have : G ^ (i + 1) * (G * u (i + 1)) = G ^ (i + 2) * u (i + 1) := by ring
          rw [this]; apply mul_le_mul_of_nonneg_left hu1; positivity
        have a2 : G ^ (i + 2) * ((2 * G) ^ (i + 1) * logB) = G * (2 * G ^ 2) ^ (i + 1) * logB := by
          ring
        have a3 : G * (2 * G ^ 2) ^ (i + 1) * logB + G ^ 2 * logB * (2 * G ^ 2) ^ (i + 1) ≤
            (2 * G ^ 2) ^ (i + 2) * logB := by
          have : G * (2 * G ^ 2) ^ (i + 1) + G ^ 2 * (2 * G ^ 2) ^ (i + 1) ≤
              (2 * G ^ 2) ^ (i + 2) := by
            rw [pow_succ (2 * G ^ 2) (i + 1)]
            have h0 : 0 ≤ (2 * G ^ 2) ^ (i + 1) := by positivity
            have hG2 : G + G ^ 2 ≤ 2 * G ^ 2 := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_left hG2 h0]
          nlinarith
        have a4 : G ^ 2 * logB * ∑ j ∈ range (i + 1), (2 * G ^ 2) ^ j ≤
            G ^ 2 * logB * (2 * G ^ 2) ^ (i + 1) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        have a5 : (2 * G ^ 2) ^ (i + 2) * logB ≤ (4 * G) ^ (3 * J + 3) * logB :=
          mul_le_mul_of_nonneg_right hpow hB
        linarith
      exact le_of_mul_le_mul_left key (by positivity)
  exact fun i hi => (inv i hi).2.2

/-! ### Lemma 7.1: KKL with growing coefficients (l.986–1010) -/

/-- **Upper length condition** (`templates.tex` l.1005–1010, `AUDIT.md` §1.1).
With `V = ⌈C_Q P^{d-1} T^d⌉`, `P^d T^{2d} ≤ H`, `q ≤ P` and `H ≤ 2qH'`, the
KKL condition `K ≤ T_KKL (N/V)^{1/d}` holds for `K = T`, `N = H'` and
`T_KKL = (4C_Q)^{1/d}`, a constant depending only on the list. -/
theorem kkl_upper_length (d : ℕ) (hd : 0 < d) (CQ : ℝ) (hCQ : 1 ≤ CQ) (P q T H H' : ℕ)
    (hq : q ≤ P) (hP : 0 < P) (hT : 0 < T)
    (hH : (P : ℝ) ^ d * (T : ℝ) ^ (2 * d) ≤ H) (hH' : (H : ℝ) ≤ 2 * q * H') :
    (T : ℝ) ≤ (4 * CQ) ^ (1 / (d : ℝ)) *
      ((H' : ℝ) / ⌈CQ * (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d⌉₊) ^ (1 / (d : ℝ)) := by
  set W : ℝ := CQ * (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d with hW
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (d - 1) := one_le_pow₀ hP1
    have h2 : (1 : ℝ) ≤ (T : ℝ) ^ d := one_le_pow₀ hT1
    have : (1 : ℝ) ≤ (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  set V : ℕ := ⌈W⌉₊ with hV
  have hV1 : (1 : ℝ) ≤ V := by
    have : W ≤ V := Nat.le_ceil W
    linarith
  have hVle : (V : ℝ) ≤ 2 * W := by
    have := Nat.ceil_lt_add_one (show 0 ≤ W by linarith)
    linarith
  -- `P^{d-1} T^{2d} ≤ 2H'`
  have hPd : (P : ℝ) ^ d = P * (P : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hkey : (P : ℝ) ^ (d - 1) * (T : ℝ) ^ (2 * d) ≤ 2 * H' := by
    have hq' : (q : ℝ) ≤ P := by exact_mod_cast hq
    have h1 : (P : ℝ) * ((P : ℝ) ^ (d - 1) * (T : ℝ) ^ (2 * d)) ≤ P * (2 * H') := by
      have : (P : ℝ) * ((P : ℝ) ^ (d - 1) * (T : ℝ) ^ (2 * d)) = (P : ℝ) ^ d * (T : ℝ) ^ (2 * d) := by
        rw [hPd]; ring
      rw [this]
      have : (2 : ℝ) * q * H' ≤ P * (2 * H') := by
        have : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
        nlinarith
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  -- `T^d V ≤ 4 C_Q H'`
  have hTd : (T : ℝ) ^ d * V ≤ 4 * CQ * H' := by
    calc (T : ℝ) ^ d * V ≤ (T : ℝ) ^ d * (2 * W) :=
          mul_le_mul_of_nonneg_left hVle (by positivity)
      _ = 2 * CQ * ((P : ℝ) ^ (d - 1) * (T : ℝ) ^ (2 * d)) := by
          rw [hW, two_mul d, pow_add]; ring
      _ ≤ 2 * CQ * (2 * H') := mul_le_mul_of_nonneg_left hkey (by linarith)
      _ = 4 * CQ * H' := by ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hVpos : (0 : ℝ) < V := by linarith
  have hratio : (T : ℝ) ^ d ≤ 4 * CQ * ((H' : ℝ) / V) := by
    rw [mul_div_assoc', le_div_iff₀ hVpos]; exact hTd
  rw [← Real.mul_rpow (by linarith) (div_nonneg (Nat.cast_nonneg _) hVpos.le)]
  calc (T : ℝ) = ((T : ℝ) ^ d) ^ (1 / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hdR.ne',
          Real.rpow_one]
    _ ≤ (4 * CQ * ((H' : ℝ) / V)) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hratio (by positivity)

/-- **KKL applied as in Lemma 7.1, with constants uniform in `P`.** Given the
KKL interface, the constants `t, C` are produced from `(d, ℓ, C_Q)` alone, and
only then are `P, q, T, H, H'` quantified. In dimension `D = 1` with
`K = T`, `N = H'` and coefficient bound `V = ⌈C_Q P^{d-1}T^d⌉`, every
configuration satisfying the hypotheses of `templates.tex` Lemma 7.1
(l.986–1010) gives the box-norm lower bound (7.1) with these `t, C`. This is
the "loss independent of `P`" requirement of l.968–969. -/
theorem kkl_box_bound_uniform_in_P (kkl : PolySzemeredi.KKLTheorem16) (d ℓ : ℕ) (hd : 0 < d)
    (CQ : ℝ) (hCQ : 1 ≤ CQ) :
    ∃ t : ℕ, 0 < t ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (P q T H H' : ℕ) (δ : ℝ), q ≤ P → 0 < P → 0 < T → 0 < H' → 0 < δ →
      (P : ℝ) ^ d * (T : ℝ) ^ (2 * d) ≤ H → (H : ℝ) ≤ 2 * q * H' →
      C * δ ^ (-C) ≤ T →
    ∀ β : Fin (ℓ + 1) → Fin (d + 1) → Fin 1 → ℤ, β 0 = 0 →
      (∀ j i a, |β j i a| ≤ ⌈CQ * (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d⌉₊) →
      (∀ j j', j ≠ j' → β j ≠ β j') →
    ∀ f : Fin (ℓ + 1) → (Fin 1 → ℤ) → ℂ,
      (∀ j x, ‖f j x‖ ≤ 1) → (∀ j x, x ∉ PolySzemeredi.boxN 1 H' → f j x = 0) →
      δ * (H' : ℝ) ^ 1 ≤ ‖PolySzemeredi.kklCount T β f‖ →
      ∀ j, (1 / C) * δ ^ C * (H' : ℝ) ^ 1 ≤
        (PolySzemeredi.boxPow (f j)
          (fun p : {j' // j' ≠ j} × Fin t =>
            β j (PolySzemeredi.degDiff (β j) (β p.1.1)) -
              β p.1.1 (PolySzemeredi.degDiff (β j) (β p.1.1)))
          (fun p => T ^ (PolySzemeredi.degDiff (β j) (β p.1.1) : ℕ))).re := by
  have hT0 : (0 : ℝ) < (4 * CQ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨t, ht, C, hC, hkkl⟩ := kkl.bound d ℓ 1 ((4 * CQ) ^ (1 / (d : ℝ))) hd hT0
  refine ⟨t, ht, C, hC, ?_⟩
  intro P q T H H' δ hq hP hT hH'0 hδ hH hH' hlow β hβ0 hβV hβne f hf1 hfsupp hcount j
  have hV : 0 < ⌈CQ * (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d⌉₊ := by
    rw [Nat.ceil_pos]
    have : (0 : ℝ) < (P : ℝ) ^ (d - 1) * (T : ℝ) ^ d := by positivity
    nlinarith
  have hup := kkl_upper_length d hd CQ hCQ P q T H H' hq hP hT hH hH'
  rw [← Real.mul_rpow (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hup
  refine hkkl T H' _ δ hT hH'0 hV hδ hlow ?_ β hβ0 (fun j i a => ?_) hβne f hf1 hfsupp hcount j
  · rw [Real.mul_rpow (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hup
    exact hup
  · exact_mod_cast hβV j i a

/-! ### The `E_i` tower: §8 closes at `E_5` (l.205–212, 1163–1166) -/
/-- `E_i = exp^{(i)}((log(2/δ))^C)` (`templates.tex` l.205–209). -/
noncomputable def Etower (i : ℕ) (C δ : ℝ) : ℝ := Real.exp^[i] (Real.log (2 / δ) ^ C)

lemma Etower_succ (i : ℕ) (C δ : ℝ) : Etower (i + 1) C δ = Real.exp (Etower i C δ) := by
  simp only [Etower, Function.iterate_succ_apply']

lemma exp_two_gt_seven : (7 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]; nlinarith

lemma exp_three_gt_nineteen : (19 : ℝ) < Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h' : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [this]; norm_num at h'; linarith

lemma log_four_bounds : (1.38 : ℝ) < Real.log 4 ∧ Real.log 4 ≤ 2 := by
  have h2 := Real.log_two_gt_d9
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine ⟨by rw [h4]; linarith, ?_⟩
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [exp_two_gt_seven]

/-- For `δ ≤ 1/2`, `log(2/δ) ≥ log 4`. -/
lemma log_two_div_ge (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : Real.log 4 ≤ Real.log (2 / δ) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ hδ]; linarith

/-- The base step of the tower comparison: `(log(2/δ))^C + 2 ≤ (log(2/δ))^{C+4}`. -/
lemma base_step (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 0 ≤ C) :
    Real.log (2 / δ) ^ C + 2 ≤ Real.log (2 / δ) ^ (C + 4) := by
  set ℓ := Real.log (2 / δ)
  have hℓ : (1.38 : ℝ) < ℓ := lt_of_lt_of_le log_four_bounds.1 (log_two_div_ge δ hδ hδ')
  have hℓ1 : (1 : ℝ) ≤ ℓ := by linarith
  have hx : 1 ≤ ℓ ^ C := Real.one_le_rpow hℓ1 hC
  rw [Real.rpow_add (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h4 : (3 : ℝ) ≤ ℓ ^ 4 := by
    have : (1.38 : ℝ) ^ 4 ≤ ℓ ^ 4 := pow_le_pow_left₀ (by norm_num) hℓ.le 4
    norm_num at this; linarith
  nlinarith

/-- `E_1 + 2 ≤ E_1'` and `3 + 2E_2 ≤ E_2'` with `C' = C + 4`. -/
lemma tower_steps (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 0 ≤ C) :
    3 + 2 * Etower 2 C δ ≤ Etower 2 (C + 4) δ := by
  have hb := base_step δ C hδ hδ' hC
  have h1 : Etower 1 C δ + 2 ≤ Etower 1 (C + 4) δ := by
    simp only [Etower, Function.iterate_one]
    calc Real.exp (Real.log (2 / δ) ^ C) + 2 ≤ Real.exp (Real.log (2 / δ) ^ C + 2) := by
          rw [Real.exp_add]
          have := exp_two_gt_seven
          have hℓ0 : 0 ≤ Real.log (2 / δ) :=
            le_trans (by linarith [log_four_bounds.1]) (log_two_div_ge δ hδ hδ')
          have : 1 ≤ Real.exp (Real.log (2 / δ) ^ C) := Real.one_le_exp (Real.rpow_nonneg hℓ0 C)
          nlinarith
      _ ≤ Real.exp (Real.log (2 / δ) ^ (C + 4)) := Real.exp_le_exp.mpr hb
  rw [Etower_succ, Etower_succ]
  calc 3 + 2 * Real.exp (Etower 1 C δ) ≤ Real.exp (Etower 1 C δ + 2) := by
        rw [Real.exp_add]
        have := exp_two_gt_seven
        have : 1 ≤ Real.exp (Etower 1 C δ) := by
          apply Real.one_le_exp
          simp only [Etower, Function.iterate_one]; exact (Real.exp_pos _).le
        nlinarith
    _ ≤ Real.exp (Etower 1 (C + 4) δ) := Real.exp_le_exp.mpr h1

/-- **§8 closes at `E_5`** (`templates.tex` l.1163–1166). If `J ≤ E_3`,
`log G ≤ E_3` and `B ≤ E_3` (all with exponent `C`), then
`(4G)^{3J+3} log B ≤ E_4` with exponent `C + 4`. So `N ≥ E_5` with exponent
`C + 4` gives `log N ≥ (4G)^{3J+3} log B`, which is the hypothesis of
`scale_recursion`. -/
theorem threshold_le_E4 (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 0 ≤ C)
    (J : ℕ) (G B : ℝ) (hJ : (J : ℝ) ≤ Etower 3 C δ) (hG : 1 ≤ G) (hGl : Real.log G ≤ Etower 3 C δ)
    (hB : 1 ≤ B) (hBl : B ≤ Etower 3 C δ) :
    (4 * G) ^ (3 * J + 3) * Real.log B ≤ Etower 4 (C + 4) δ := by
  set A := Etower 3 C δ with hA
  set E2 := Etower 2 C δ with hE2
  have hAexp : A = Real.exp E2 := Etower_succ 2 C δ
  have hE2pos : 0 ≤ E2 := by
    rw [hE2, Etower_succ]; exact (Real.exp_pos _).le
  have hA1 : 1 ≤ A := by rw [hAexp]; exact Real.one_le_exp hE2pos
  have hE2A : E2 ≤ A := by rw [hAexp]; linarith [Real.add_one_le_exp E2]
  -- `(4G)^{3J+3} = exp((3J+3) log(4G))`
  have h4G : 0 < 4 * G := by linarith
  have hpow : (4 * G) ^ (3 * J + 3) = Real.exp ((3 * J + 3 : ℕ) * Real.log (4 * G)) := by
    rw [← Real.exp_log (pow_pos h4G _), Real.log_pow]
  have hlog4G : Real.log (4 * G) ≤ 2 + A := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [log_four_bounds.2]
  have hlog4G0 : 0 ≤ Real.log (4 * G) := Real.log_nonneg (by linarith)
  have hlogB : Real.log B ≤ Real.exp E2 := by
    rw [← hAexp]; exact le_trans (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < B)]) hBl
  have hlogB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  have hexpo : ((3 * J + 3 : ℕ) : ℝ) * Real.log (4 * G) ≤ (3 * A + 3) * (2 + A) := by
    push_cast
    apply mul_le_mul (by linarith) hlog4G hlog4G0 (by linarith)
  have hstep1 : (4 * G) ^ (3 * J + 3) * Real.log B ≤ Real.exp ((3 * A + 3) * (2 + A) + A) := by
    rw [hpow, Real.exp_add]
    apply mul_le_mul (Real.exp_le_exp.mpr hexpo) _ hlogB0 (Real.exp_pos _).le
    exact hlogB.trans (Real.exp_le_exp.mpr hE2A)
  have hstep2 : (3 * A + 3) * (2 + A) + A ≤ Real.exp (3 + 2 * E2) := by
    rw [Real.exp_add, show 2 * E2 = E2 + E2 by ring, Real.exp_add, ← hAexp]
    have := exp_three_gt_nineteen
    nlinarith
  have hstep3 : 3 + 2 * E2 ≤ Etower 2 (C + 4) δ := tower_steps δ C hδ hδ' hC
  calc (4 * G) ^ (3 * J + 3) * Real.log B ≤ Real.exp ((3 * A + 3) * (2 + A) + A) := hstep1
    _ ≤ Real.exp (Real.exp (3 + 2 * E2)) := Real.exp_le_exp.mpr hstep2
    _ ≤ Real.exp (Real.exp (Etower 2 (C + 4) δ)) :=
        Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hstep3)
    _ = Etower 4 (C + 4) δ := by simp only [Etower, Function.iterate_succ_apply']

/-- **End of the iteration** (`templates.tex` l.1163–1170). With `J`, `log G`
and `B` bounded by `E_3` (exponent `C`) and `log N ≥ E_4` (exponent `C+4`,
i.e. `N ≥ E_5`), all `J` subdivisions can be performed. -/
theorem all_rounds_performable (δ C : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hC : 0 ≤ C)
    (J : ℕ) (G B logN : ℝ) (hJ : (J : ℝ) ≤ Etower 3 C δ) (hG : 1 ≤ G)
    (hGl : Real.log G ≤ Etower 3 C δ) (hB : 1 ≤ B) (hBl : B ≤ Etower 3 C δ)
    (hN : Etower 4 (C + 4) δ ≤ logN)
    (u v : ℕ → ℝ) (hu0 : u 0 = Real.log B) (hv0 : v 0 = logN)
    (hstep : ∀ i, G * u i ≤ v i → u (i + 1) ≤ 2 * G * u i ∧ v i / G - G * u i ≤ v (i + 1)) :
    ∀ i ≤ J, G * u i ≤ v i :=
  scale_recursion G (Real.log B) logN J hG (Real.log_nonneg hB) u v hu0 hv0 hstep
    ((threshold_le_E4 δ C hδ hδ' hC J G B hJ hG hGl hB hBl).trans hN)

end PolySzemeredi.Iteration
