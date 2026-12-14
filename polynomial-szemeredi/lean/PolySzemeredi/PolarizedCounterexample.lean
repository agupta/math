import Mathlib

/-!
# The explicit signed table of `polarized.tex` §8 (`sec:gap`)

This file is unconditional. It uses only Mathlib and no external interface.
It certifies by exact rational polynomial arithmetic the **explicit, finite**
part of the strict-gap construction of `polarized.tex`, Section 8
("A signed table", l.1120–1165).

## What is (and is not) formalized

`polarized.tex` Theorem `thm:gap` proves a strict gap at a position: the
algebraic complexity is `≤ 3` while the polarized (true / Host–Kra) complexity
is `4`. Its §8 construction has two independent tasks (l.1110–1116):

1. **A signed table** (l.1120–1165). Finitely many integer polynomials and an
   integer signed sum `L` such that a scalar fourth power survives `L` while
   the two-input quartic `B(u,v) = u³v - 2u²v² + uv³` is annihilated.
   **This file formalizes all of it.** That covers `(eq:low)`, `(eq:lower)` and
   both halves of `(eq:contrast)`, plus the partition weights `19, -39, 21`.
2. **Padding by coordinates** (l.1167 ff.). The signed table is embedded in
   `E = 𝔽₂^e` through Walsh characters. A *probabilistic* lemma (Lemma 8.1)
   then guarantees that `L` is the only leading row of a scalar quartic
   relation. This step is **not explicit**. It needs `|E|` astronomically large
   (`|E| ≥ 2^87`, see `AUDIT.md` §3.3), so no finite rational certificate for
   "alg ≤ 3, polarized = 4" exists to be checked here. It is **not**
   formalized. In particular, `thm:gap` itself is not formalized.

## Conventions

* `q0 b c d = Y + bY² + cY³ + dY⁴ + e₀Y⁵ + fY⁶` with
  `e₀ = -2bd - c² - b²c` and `f = -b e₀ - cd` (l.1133–1136).
* The paper's rows are the polynomials `q(Y) = u · q0(vY)`, and its signed sum
  is `L = ∑_rows w · [u⁴ v⁷]` (l.1146–1148). We model the sample `u · q0(v y)`
  at a point `y` as `qq k y ∈ ℚ[v][u]`, with outer variable `u` and inner
  variable `v`. `L` is then an explicit `ℚ`-linear functional on such families.
* The interpolation on `u = 0,…,4` and `v = 0,…,24` (l.1146–1148) is one
  standard way to *evaluate* the coefficient functional `[u⁴ v⁷]` on
  polynomials of `u`-degree `≤ 4` and `v`-degree `≤ 24`. `coeff_eq_sum_eval`
  below proves that such a representation by finitely many point evaluations
  with fixed rational weights exists.
-/

open Polynomial Finset

namespace PolySzemeredi.Polarized

section Symbolic

variable {R : Type*} [CommRing R]

/-- `e₀ = -2bd - c² - b²c` (`polarized.tex` l.1135). -/
def e0 (b c d : R) : R := -2 * b * d - c ^ 2 - b ^ 2 * c

/-- `f = -b e₀ - cd` (`polarized.tex` l.1135). -/
def f6 (b c d : R) : R := -b * e0 b c d - c * d

/-- `q₀(Y) = Y + bY² + cY³ + dY⁴ + e₀Y⁵ + fY⁶` (`polarized.tex` l.1134). -/
noncomputable def q0 (b c d : R) : R[X] :=
  X + C b * X ^ 2 + C c * X ^ 3 + C d * X ^ 4 + C (e0 b c d) * X ^ 5 + C (f6 b c d) * X ^ 6

/-- The coefficient list of `q₀`. -/
def q0coeff (b c d : R) : ℕ → R
  | 1 => 1
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e0 b c d
  | 6 => f6 b c d
  | _ => 0

lemma coeff_q0 (b c d : R) (n : ℕ) : (q0 b c d).coeff n = q0coeff b c d n := by
  simp only [q0, coeff_add, coeff_X, coeff_C_mul, coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [q0coeff]

lemma q0_eval_zero (b c d : R) : (q0 b c d).eval 0 = 0 := by simp [q0]

lemma q0_natDegree_le (b c d : R) : (q0 b c d).natDegree ≤ 6 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have : 6 < n := by exact_mod_cast hn
  rw [coeff_q0]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  all_goals first | omega | rfl

/-- `(eq:low)`, `j = 1`. -/
theorem coeff_seven_q0 (b c d : R) : (q0 b c d).coeff 7 = 0 := by
  rw [coeff_q0]; rfl

/-- `(eq:low)`, `j = 2`, as a polynomial identity in `b, c, d`. -/
theorem coeff_seven_q0_sq (b c d : R) : ((q0 b c d) ^ 2).coeff 7 = 0 := by
  simp only [pow_two, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_zero, coeff_q0]
  simp [q0coeff, f6]; ring

/-- `(eq:low)`, `j = 3`, as a polynomial identity in `b, c, d`. -/
theorem coeff_seven_q0_cube (b c d : R) : ((q0 b c d) ^ 3).coeff 7 = 0 := by
  simp only [pow_succ, pow_zero, one_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_zero, coeff_q0]
  simp [q0coeff, e0]; ring

/-- The fourth power: `[Y⁷] q₀⁴ = 4d + 12bc + 4b³`. These are the three
partitions `1114, 1123, 1222` of `polarized.tex` l.1150–1152. -/
theorem coeff_seven_q0_pow_four (b c d : R) :
    ((q0 b c d) ^ 4).coeff 7 = 4 * d + 12 * b * c + 4 * b ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_zero, coeff_q0]
  simp [q0coeff]; ring

/-- `(eq:low)` is preserved for `q(Y) = u q₀(vY)` (`polarized.tex` l.1137). -/
theorem coeff_seven_scaled_pow (b c d u v : R) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 3) :
    ((C u * (q0 b c d).comp (C v * X)) ^ j).coeff 7 = 0 := by
  rw [mul_pow, ← C_pow, coeff_C_mul, ← pow_comp, comp_C_mul_X_coeff]
  obtain ⟨h1, h3⟩ := hj
  interval_cases j
  · simp [coeff_seven_q0]
  · simp [coeff_seven_q0_sq]
  · simp [coeff_seven_q0_cube]

end Symbolic

/-! ### The three rows and the signed functional `L` -/

/-- The quartic `B(u,v) = u³v - 2u²v² + uv³` (`polarized.tex` l.1113). -/
def Bq {S : Type*} [CommRing S] (u v : S) : S := u ^ 3 * v - 2 * u ^ 2 * v ^ 2 + u * v ^ 3

lemma Bq_eq {S : Type*} [CommRing S] (u v : S) : Bq u v = u * v * (u - v) ^ 2 := by
  unfold Bq; ring

lemma Bq_comm {S : Type*} [CommRing S] (u v : S) : Bq u v = Bq v u := by
  unfold Bq; ring

/-- The rows `(b,c,d) = (0,0,1), (1,1,0), (1,0,0)` (`polarized.tex` l.1140–1142). -/
def row : Fin 3 → ℚ × ℚ × ℚ := ![(0, 0, 1), (1, 1, 0), (1, 0, 0)]

/-- The weights `19/4, -13/4, 34/4` (`polarized.tex` l.1143). -/
def wt : Fin 3 → ℚ := ![19 / 4, -13 / 4, 34 / 4]

@[simp] lemma row_zero : row 0 = (0, 0, 1) := rfl
@[simp] lemma row_one : row 1 = (1, 1, 0) := rfl
@[simp] lemma row_two : row 2 = (1, 0, 0) := rfl
@[simp] lemma wt_zero : wt 0 = 19 / 4 := rfl
@[simp] lemma wt_one : wt 1 = -13 / 4 := rfl
@[simp] lemma wt_two : wt 2 = 34 / 4 := rfl

/-- The row polynomial `q₀` for row `k`. -/
noncomputable def qrow (k : Fin 3) : ℚ[X] := q0 (row k).1 (row k).2.1 (row k).2.2

/-- The sample `u · q₀(v y)` of row `k` at the point `y`, as an element of
`ℚ[v][u]` (outer variable `u`). -/
noncomputable def qq (k : Fin 3) (y : ℚ) : ℚ[X][X] := C ((qrow k).comp (C y * X)) * X

/-- The signed functional `L(Φ) = ∑_rows w · [u⁴ v⁷] Φ_row`
(`polarized.tex` l.1146–1148). -/
noncomputable def L (Φ : Fin 3 → ℚ[X][X]) : ℚ := ∑ k, wt k * ((Φ k).coeff 4).coeff 7

/-- The rows are explicit polynomials with integer coefficients. -/
lemma qrow_explicit :
    qrow 0 = X + X ^ 4 ∧ qrow 1 = X + X ^ 2 + X ^ 3 - 2 * X ^ 5 + 2 * X ^ 6 ∧
      qrow 2 = X + X ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [qrow, row_zero, row_one, row_two, q0, e0, f6]
    simp only [map_zero, map_one, map_neg, map_sub, map_mul, map_pow, map_ofNat]
    ring

/-- `(eq:low)` on each row, for `j = 1, 2, 3`. -/
theorem eq_low (k : Fin 3) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ 3) : ((qrow k) ^ j).coeff 7 = 0 := by
  obtain ⟨h1, h3⟩ := hj
  interval_cases j
  · simpa using coeff_seven_q0 (R := ℚ) _ _ _
  · exact coeff_seven_q0_sq _ _ _
  · exact coeff_seven_q0_cube _ _ _

/-- `(eq:lower)`: `L(∏_{l=1}^j q(Y_l)) = 0` for `0 ≤ j ≤ 3`, at all points
`y₁, …, y_j`. The case `j = 0` says that the signed table has total mass zero. -/
theorem eq_lower {j : ℕ} (hj : j ≤ 3) (ys : Fin j → ℚ) :
    L (fun k => ∏ l, qq k (ys l)) = 0 := by
  unfold L
  refine Finset.sum_eq_zero fun k _ => ?_
  beta_reduce
  have : ∏ l, qq k (ys l) = C (∏ l, (qrow k).comp (C (ys l) * X)) * X ^ j := by
    simp only [qq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_prod]
  rw [this, coeff_C_mul_X_pow, if_neg (by omega), coeff_zero, mul_zero]

lemma Bq_qq (k : Fin 3) (y y' : ℚ) :
    Bq (qq k y) (qq k y') = C (Bq ((qrow k).comp (C y * X)) ((qrow k).comp (C y' * X))) * X ^ 4 := by
  simp only [qq, Bq, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- The `v⁷`-coefficient of `B(q(vy), q(vy'))`, row by row. -/
noncomputable def bRow (k : Fin 3) (y y' : ℚ) : ℚ :=
  (Bq ((qrow k).comp (C y * X)) ((qrow k).comp (C y' * X))).coeff 7

lemma bRow_formula (k : Fin 3) (y y' : ℚ) :
    bRow k y y' =
      (((qrow k).comp (C y * X)) ^ 3 * (qrow k).comp (C y' * X)).coeff 7
      - 2 * (((qrow k).comp (C y * X)) ^ 2 * ((qrow k).comp (C y' * X)) ^ 2).coeff 7
      + ((qrow k).comp (C y * X) * ((qrow k).comp (C y' * X)) ^ 3).coeff 7 := by
  simp only [bRow, Bq, coeff_add, coeff_sub, mul_assoc, coeff_ofNat_mul]

/-- First half of `(eq:contrast)`: `L(B(q(Y), q(Y'))) = 0` at all points `y, y'`.
Since `ℚ` is infinite, this says that the total-degree-7 part of the signed sum
of `B(q₀(Y), q₀(Y'))` vanishes identically. -/
theorem eq_contrast_B (y y' : ℚ) : L (fun k => Bq (qq k y) (qq k y')) = 0 := by
  have hk : ∀ k, ((Bq (qq k y) (qq k y')).coeff 4).coeff 7 = bRow k y y' := fun k => by
    rw [Bq_qq, coeff_C_mul_X_pow, if_pos rfl, bRow]
  simp only [L, hk, bRow_formula, Fin.sum_univ_three]
  simp only [pow_succ, pow_zero, one_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_zero, comp_C_mul_X_coeff, qrow, coeff_q0]
  simp [q0coeff, e0, f6]
  ring

/-- Second half of `(eq:contrast)`: `L([Y⁷] q⁴) = 1 ≠ 0`. The row values are
`4, 16, 4`, and `19/4·4 - 13/4·16 + 34/4·4 = 1`. -/
theorem eq_contrast_four : L (fun k => (qq k 1) ^ 4) = 1 := by
  have hk : ∀ k, (((qq k 1) ^ 4).coeff 4).coeff 7 = 4 * (row k).2.2 + 12 * (row k).1 * (row k).2.1
      + 4 * (row k).1 ^ 3 := fun k => by
    rw [qq, mul_pow, ← C_pow, coeff_C_mul_X_pow, if_pos rfl, map_one, one_mul, comp_X,
      qrow, coeff_seven_q0_pow_four]
  simp only [L, hk, Fin.sum_univ_three]
  norm_num

theorem eq_contrast_four_ne_zero : L (fun k => (qq k 1) ^ 4) ≠ 0 := by
  rw [eq_contrast_four]; exact one_ne_zero

/-- The partition table (`polarized.tex` l.1153–1159). The weights of the
partitions `1114, 1123, 1222` in `L(q⁴)` are the signed means of `4d, 12bc, 4b³`.
They are `19, -39, 21` and sum to `1`. -/
theorem partition_weights :
    ∑ k, wt k * (4 * (row k).2.2) = 19 ∧
    ∑ k, wt k * (12 * (row k).1 * (row k).2.1) = -39 ∧
    ∑ k, wt k * (4 * (row k).1 ^ 3) = 21 := by
  simp only [Fin.sum_univ_three]
  norm_num

/-- Non-degeneracy: the cancellation in `eq_contrast_B` is genuine. No single
row annihilates the degree-7 part of `B`. At `(y, y') = (1, 2)` the row values
are `78, 318, 78`. -/
theorem bRow_one_two : bRow 0 1 2 = 78 ∧ bRow 1 1 2 = 318 ∧ bRow 2 1 2 = 78 := by
  simp only [bRow_formula]
  simp only [pow_succ, pow_zero, one_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ, sum_range_zero, comp_C_mul_X_coeff, qrow, coeff_q0]
  norm_num [q0coeff, e0, f6]

/-! ### Coefficient extraction as a finite signed sum of evaluations -/

/-- A coefficient of a polynomial of degree `≤ n` is a fixed rational linear
combination of its values at `0, 1, …, n` (Lagrange interpolation). This is the
mechanism behind "extract `[u⁴v⁷]` by interpolation" (`polarized.tex`
l.1146–1148). It turns `L` into a finite signed sum over the integer
polynomials `a · q₀(bY)`. -/
theorem coeff_eq_sum_eval (n m : ℕ) :
    ∃ μ : Fin (n + 1) → ℚ, ∀ p : ℚ[X], p.natDegree ≤ n →
      p.coeff m = ∑ a : Fin (n + 1), μ a * p.eval (a : ℚ) := by
  classical
  let v : Fin (n + 1) → ℚ := fun a => (a : ℚ)
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) := by
    intro a _ b _ h
    have h' : ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) := h
    exact Fin.ext (by exact_mod_cast h')
  refine ⟨fun a => (Lagrange.basis univ v a).coeff m, fun p hp => ?_⟩
  have hdeg : p.degree < (univ : Finset (Fin (n + 1))).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, finset_sum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_C_mul, mul_comm]

end PolySzemeredi.Polarized
