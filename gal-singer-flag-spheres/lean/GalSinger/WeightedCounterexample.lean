import Mathlib

/-!
# The `K_{4,4}` weighted kernel formula (`weighted-counterexample.tex`)

Theorem 1.1 of the paper (ll. 55–63) identifies the weighted von Neumann kernel
dimension `f(q)` of an explicit element `A ∈ ℤW`, with `W` the right-angled
Coxeter group of `K_{4,4}`, with the closed form `F(q)` defined below.  Mathlib
has no Hecke–von Neumann algebras, so that **identification is not formalised**;
see `AUDIT.md`.  What is machine-checked here is every elementary claim the
paper makes *about the closed form* (ll. 58–71 and 80–90):

* the two expressions in (1.1) agree: `fa_eq_piece`;
* on `1/(n+1) < a ≤ 1/n` the closed form is the quadratic
  `pieceA n a = -1 + (2n+2)a - n(n+1)a²`, and these quadratics are pairwise
  distinct: `fa_eq_pieceA`, `pieceA_injective`;
* **no finite list of rational functions** in `q` gives the values of `F` on any
  left neighbourhood `(1-δ, 1)` of `q = 1`, even with an arbitrary pointwise
  rule for choosing a member: `F_not_finitely_rational`;
* on the equal-weight line the pieces have the arithmetic form
  `N₀ + N₁/(1+q) + N₂/(1+q)²` with integers
  `N₀ = -(n²+3n+3)`, `N₁ = 4(n+1)²`, `N₂ = -4n(n+1)`: `F_eq_integer_form`;
* hence **no locally bounded integer numerators** work: `F_not_bounded_integer_form`;
* `a ≤ fa a ≤ a + a²/4`, so the changes of formula accumulate at `q = 1`, where
  both branches tend to `0`: `fa_bounds`.
-/

namespace GalSinger.Weighted

open Polynomial Set

/-- The closed form (1.1) as a function of `a = (1-q)/(1+q)`:
`a + a²{1/a}(1-{1/a})`. -/
noncomputable def fa (a : ℝ) : ℝ := a + a ^ 2 * Int.fract (1 / a) * (1 - Int.fract (1 / a))

/-- The closed form of Theorem 1 as a function of the weight `q > 0`. -/
noncomputable def F (q : ℝ) : ℝ := if q < 1 then fa ((1 - q) / (1 + q)) else (q - 1) / (q + 1)

/-- **(1.1)**: both expressions of the paper agree, with `n = ⌊1/a⌋`. -/
theorem fa_eq_piece (a : ℝ) (ha : a ≠ 0) :
    fa a = a + ((⌊1 / a⌋ + 1) * a - 1) * (1 - ⌊1 / a⌋ * a) := by
  unfold fa
  rw [Int.fract]
  field_simp
  ring

/-- The quadratic piece on `1/(n+1) < a ≤ 1/n`. -/
def pieceA (n : ℕ) (a : ℝ) : ℝ := -1 + (2 * n + 2) * a - n * (n + 1) * a ^ 2

theorem fa_eq_pieceA (n : ℕ) (a : ℝ) (h1 : 1 / ((n : ℝ) + 1) < a) (h2 : a * n ≤ 1) :
    fa a = pieceA n a := by
  have ha : 0 < a := lt_trans (by positivity) h1
  have hfl : ⌊1 / a⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ ha]; push_cast; linarith
    · rw [div_lt_iff₀ ha]; push_cast
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
  rw [fa_eq_piece a ha.ne', hfl, pieceA]
  push_cast
  ring

/-- The pieces are pairwise distinct quadratics. -/
theorem pieceA_injective {n m : ℕ} (h : ∀ a, pieceA n a = pieceA m a) : n = m := by
  have h1 := h 1
  have h2 := h (-1)
  simp only [pieceA] at h1 h2
  have : (n : ℝ) = m := by nlinarith
  exact_mod_cast this

/-- The polynomial `(1+q)² · F(q)` on the `q`-interval of the `n`-th piece. -/
noncomputable def pieceQ (n : ℕ) : ℝ[X] :=
  -(1 + X) ^ 2 + C (2 * (n : ℝ) + 2) * ((1 - X) * (1 + X)) - C ((n : ℝ) * (n + 1)) * (1 - X) ^ 2

/-- The `q`-interval on which `⌊(1+q)/(1-q)⌋ = n`. -/
def Jq (n : ℕ) : Set ℝ := Ioo (((n : ℝ) - 1) / (n + 1)) (n / (n + 2))

theorem F_on_Jq (n : ℕ) (q : ℝ) (hq : q ∈ Jq n) :
    F q * (1 + q) ^ 2 = (pieceQ n).eval q := by
  obtain ⟨hlo, hhi⟩ := hq
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  rw [div_lt_iff₀ hn1] at hlo
  rw [lt_div_iff₀ hn2] at hhi
  have hq1 : q < 1 := by nlinarith
  have hq0 : 0 < 1 + q := by nlinarith
  have ha : (1 - q) / (1 + q) * n ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hq0]; nlinarith
  have ha' : 1 / ((n : ℝ) + 1) < (1 - q) / (1 + q) := by
    rw [div_lt_div_iff₀ hn1 hq0]; nlinarith
  rw [F, if_pos hq1, fa_eq_pieceA n _ ha' ha, pieceA, pieceQ]
  simp only [eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_C, eval_one, eval_X]
  field_simp

theorem pieceQ_injective {n m : ℕ} (h : pieceQ n = pieceQ m) : n = m := by
  have h1 := congrArg (eval (-1)) h
  simp only [pieceQ, eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_C, eval_one,
    eval_X] at h1
  have : (n : ℝ) * (n + 1) = m * (m + 1) := by nlinarith
  have : (n : ℝ) = m := by nlinarith
  exact_mod_cast this

theorem Jq_infinite (n : ℕ) : (Jq n).Infinite := by
  apply Set.Ioo_infinite
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem Jq_subset (n : ℕ) (δ : ℝ) (hn : 2 ≤ δ * (n + 1)) : Jq n ⊆ Ioo (1 - δ) 1 := by
  rintro q ⟨hlo, hhi⟩
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn2 : (0 : ℝ) < n + 2 := by positivity
  rw [div_lt_iff₀ hn1] at hlo
  rw [lt_div_iff₀ hn2] at hhi
  constructor <;> nlinarith

/-- **No finite list of rational functions** (paper ll. 66–71): for any `δ > 0`
and any finite family of rational functions `P j / Q j`, it is false that at
every `q ∈ (1-δ, 1)` some member of the family is defined and equals `F(q)`. -/
theorem F_not_finitely_rational (δ : ℝ) (hδ : 0 < δ) {ι : Type*} [Finite ι]
    (P Q : ι → ℝ[X]) :
    ¬ ∀ q ∈ Ioo (1 - δ) 1, ∃ j, (Q j).eval q ≠ 0 ∧ F q = (P j).eval q / (Q j).eval q := by
  intro hrep
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  -- for each piece `n ≥ N`, some member agrees with the piece identically
  have hpick : ∀ n : ℕ, ∃ j, Q j ≠ 0 ∧ pieceQ (n + N) * Q j = P j * (1 + X) ^ 2 := by
    intro n
    have hsub : Jq (n + N) ⊆ ⋃ j, {q | q ∈ Jq (n + N) ∧ (Q j).eval q ≠ 0 ∧
        F q = (P j).eval q / (Q j).eval q} := by
      intro q hq
      have hqI : q ∈ Ioo (1 - δ) 1 := Jq_subset (n + N) δ (by
        rw [div_lt_iff₀ hδ] at hN; push_cast; nlinarith) hq
      obtain ⟨j, hj⟩ := hrep q hqI
      exact mem_iUnion.mpr ⟨j, hq, hj⟩
    have : ∃ j, {q | q ∈ Jq (n + N) ∧ (Q j).eval q ≠ 0 ∧
        F q = (P j).eval q / (Q j).eval q}.Infinite := by
      by_contra hfin
      push_neg at hfin
      exact Jq_infinite (n + N) ((Set.finite_iUnion fun j => hfin j).subset hsub)
    obtain ⟨j, hj⟩ := this
    obtain ⟨q0, hq0⟩ := hj.nonempty
    refine ⟨j, fun h0 => hq0.2.1 (by rw [h0, eval_zero]), ?_⟩
    apply Polynomial.eq_of_infinite_eval_eq
    refine hj.mono fun q hq => ?_
    obtain ⟨hqJ, hQ, hF⟩ := hq
    have h1 := F_on_Jq (n + N) q hqJ
    rw [hF] at h1
    simp only [Set.mem_setOf_eq, eval_mul, eval_pow, eval_add, eval_one, eval_X]
    rw [← h1]
    field_simp
  choose j hjQ hj using hpick
  obtain ⟨n, m, hnm, hjnm⟩ := Finite.exists_ne_map_eq_of_infinite j
  have h := hj n
  rw [hjnm, ← hj m] at h
  have := pieceQ_injective (mul_right_cancel₀ (hjQ m) h)
  omega

/-- On the equal-weight line the pieces have the arithmetic form of the
right-angled weighted Atiyah conjecture with cliques of size at most two
(paper ll. 80–84). -/
theorem F_eq_integer_form (n : ℕ) (q : ℝ) (hq : q ∈ Jq n) :
    F q = (-((n : ℤ) ^ 2 + 3 * n + 3) : ℤ) + ((4 * ((n : ℤ) + 1) ^ 2 : ℤ) : ℝ) / (1 + q) +
      ((-4 * (n : ℤ) * (n + 1) : ℤ) : ℝ) / (1 + q) ^ 2 := by
  have h := F_on_Jq n q hq
  have hq0 : 0 < 1 + q := by
    obtain ⟨hlo, -⟩ := hq
    have : (-1 : ℝ) ≤ ((n : ℝ) - 1) / (n + 1) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have hF : F q = (pieceQ n).eval q / (1 + q) ^ 2 := by
    rw [← h]; field_simp
  rw [hF]
  simp only [pieceQ, eval_add, eval_sub, eval_neg, eval_pow, eval_mul, eval_C, eval_one, eval_X]
  push_cast
  field_simp
  ring

/-- **No locally bounded integer numerators** (paper ll. 84–85): for any bound
`B` and any `δ > 0`, the values of `F` on `(1-δ, 1)` cannot be given pointwise
by expressions `N₀ + N₁/(1+q) + N₂/(1+q)²` with integers `|Nᵢ| ≤ B`. -/
theorem F_not_bounded_integer_form (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ¬ ∀ q ∈ Ioo (1 - δ) 1, ∃ N : Fin 3 → ℤ, (∀ i, |N i| ≤ B) ∧
      F q = N 0 + (N 1 : ℝ) / (1 + q) + (N 2 : ℝ) / (1 + q) ^ 2 := by
  intro h
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  let ι := {N : Fin 3 → ℤ // ∀ i, |N i| ≤ B}
  have : Finite ι := by
    have : Set.Finite {N : Fin 3 → ℤ | ∀ i, |N i| ≤ B} := by
      have := Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (-(B : ℤ)) B)
        (fun _ => Set.finite_Icc _ _)
      refine this.subset fun N hN i _ => ?_
      exact abs_le.mp (hN i)
    exact this.to_subtype
  refine F_not_finitely_rational δ' hδ'0 (ι := ι)
    (fun N => C ((N.1 0 : ℝ)) * (1 + X) ^ 2 + C ((N.1 1 : ℝ)) * (1 + X) + C ((N.1 2 : ℝ)))
    (fun _ => (1 + X) ^ 2) fun q hq => ?_
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨N, hNB, hF⟩ := h q ⟨by linarith [hq.1], hq.2⟩
  have hq0 : 0 < 1 + q := by linarith [hq.1]
  refine ⟨⟨N, hNB⟩, by simp only [eval_pow, eval_add, eval_one, eval_X]; positivity, ?_⟩
  rw [hF]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_one, eval_X]
  field_simp

/-- `a ≤ fa a ≤ a + a²/4`: the closed form tends to `0` as `q → 1⁻`. -/
theorem fa_bounds (a : ℝ) : a ≤ fa a ∧ fa a ≤ a + a ^ 2 / 4 := by
  have h0 := Int.fract_nonneg (1 / a)
  have h1 := Int.fract_lt_one (1 / a)
  have hsq := sq_nonneg a
  unfold fa
  constructor
  · nlinarith [mul_nonneg (mul_nonneg hsq h0) (sub_nonneg.mpr h1.le)]
  · nlinarith [mul_nonneg hsq (sq_nonneg (Int.fract (1 / a) - 1 / 2))]

/-- **The paper's remark is false on the right** (AUDIT Part II, Issue W1): on
every right neighbourhood of `q = 1` the closed form is the single rational
function `(q-1)/(q+1)` (Theorem 1.1, l. 62), contrary to the wording "any
one-sided neighborhood" at ll. 66–68.  Only left neighbourhoods are covered by
`F_not_finitely_rational`. -/
theorem F_right_rational (q : ℝ) (hq : 1 ≤ q) :
    (X + 1 : ℝ[X]).eval q ≠ 0 ∧ F q = (X - 1 : ℝ[X]).eval q / (X + 1 : ℝ[X]).eval q := by
  simp only [eval_add, eval_sub, eval_X, eval_one]
  exact ⟨by linarith, by rw [F, if_neg (not_lt.mpr hq)]⟩

/-! ### The chain decomposition (paper ll. 275–296, 356–365) -/

/-- `d_m = (1 - m a)₊`, the trace of `D_m` (Lemma 3.1). -/
noncomputable def dChain (a : ℝ) (m : ℕ) : ℝ := max 0 (1 - m * a)

/-- `c_m = d_{m-1} - 2 d_m + d_{m+1}`, the trace of `W_m` (l. 279). -/
noncomputable def cChain (a : ℝ) (m : ℕ) : ℝ :=
  dChain a (m - 1) - 2 * dChain a m + dChain a (m + 1)

theorem dChain_of_le {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : m ≤ ⌊1 / a⌋₊) :
    dChain a m = 1 - m * a := by
  have h1 : (m : ℝ) ≤ 1 / a := le_trans (by exact_mod_cast hm) (Nat.floor_le (by positivity))
  rw [le_div_iff₀ ha] at h1
  rw [dChain, max_eq_right (by linarith)]

theorem dChain_of_gt {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : ⌊1 / a⌋₊ < m) : dChain a m = 0 := by
  have h1 : 1 / a < m := by
    have := Nat.lt_floor_add_one (1 / a)
    have h2 : ((⌊1 / a⌋₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
    linarith
  rw [div_lt_iff₀ ha] at h1
  rw [dChain, max_eq_left (by linarith)]

/-- Only `c_n d_n` survives, `n = ⌊1/a⌋` (ll. 363–365). -/
theorem cChain_mul_dChain {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) :
    cChain a m * dChain a m =
      if m = ⌊1 / a⌋₊ then ((⌊1 / a⌋₊ + 1) * a - 1) * (1 - ⌊1 / a⌋₊ * a) else 0 := by
  set n := ⌊1 / a⌋₊
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [if_neg hlt.ne, cChain, dChain_of_le ha (by omega : m - 1 ≤ n), dChain_of_le ha hlt.le,
      dChain_of_le ha (by omega : m + 1 ≤ n)]
    push_cast [Nat.cast_sub hm]
    ring
  · rw [if_pos rfl, cChain, dChain_of_le ha (by omega : n - 1 ≤ n), dChain_of_le ha le_rfl,
      dChain_of_gt ha (by omega : n < n + 1)]
    push_cast [Nat.cast_sub hm]
    ring
  · rw [if_neg hgt.ne', dChain_of_gt ha hgt, mul_zero]

/-- **The chain decomposition evaluates to (1.1)** (ll. 356–365):
`f = a + ∑_{m ≥ 1} c_m d_m` equals the closed form, for `0 < a < 1`. -/
theorem chain_sum_eq_fa {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    a + ∑ m ∈ Finset.Icc 1 (⌊1 / a⌋₊ + 1), cChain a m * dChain a m = fa a := by
  have hn1 : 1 ≤ ⌊1 / a⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ ha]; linarith
  rw [Finset.sum_congr rfl fun m hm => cChain_mul_dChain ha (Finset.mem_Icc.mp hm).1,
    Finset.sum_ite_eq' (Finset.Icc 1 (⌊1 / a⌋₊ + 1)) ⌊1 / a⌋₊,
    if_pos (Finset.mem_Icc.mpr ⟨hn1, by omega⟩), fa_eq_piece a ha.ne']
  have : ((⌊1 / a⌋₊ : ℕ) : ℝ) = ((⌊1 / a⌋ : ℤ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor (by positivity)]; rfl
  rw [this]

end GalSinger.Weighted
