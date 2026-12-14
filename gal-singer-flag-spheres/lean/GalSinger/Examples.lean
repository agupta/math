import GalSinger.LinkGamma

/-!
# Consistency witness: the pentagon

The hypothesis structures `PureResolutionOutput` and `PositivityOutput` used
for Theorem 1.1 are satisfiable by a non-trivial complex.  For the boundary of
a pentagon (`n = 5`, `d = 2`, `s = 3`, `N = 2⁵ = 32`) the paper's minimal
resolution has `b₀ = 40`, `b₁ = 8`:
`(N/4)(5z³ - z⁵) = 40 z³ - 8 z⁵`.  The formula of Theorem 1.1 then returns
`γ₁ = (4/32)·8 = 1`, the known value for the pentagon (`h = 1 + 3t + t²`).
-/

namespace GalSinger

open Polynomial Finset

/-- The faces of the pentagon on `Fin 5`: the empty face, five vertices and the
five edges `{i, i+1}`. -/
def pentagonFaces : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Finset (Fin 5))).filter fun F =>
    F.card ≤ 1 ∨ F = {0, 1} ∨ F = {1, 2} ∨ F = {2, 3} ∨ F = {3, 4} ∨ F = {0, 4}

/-- The pentagon as a `FinComplex`. -/
def pentagon : FinComplex (Fin 5) where
  faces := pentagonFaces
  empty_mem := by decide
  down_closed := by decide

theorem pentagon_card_le (F : Finset (Fin 5)) (hF : F ∈ pentagon.faces) : F.card ≤ 2 := by
  revert F; decide

/-- Sum of a function of the cardinality over the faces of the pentagon. -/
theorem pentagon_sum_card {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ F ∈ pentagon.faces, g F.card = g 0 + 5 • g 1 + 5 • g 2 := by
  rw [Finset.sum_comp]
  have himg : pentagon.faces.image Finset.card = {0, 1, 2} := by decide
  rw [himg]
  have h0 : #{F ∈ pentagon.faces | F.card = 0} = 1 := by decide
  have h1 : #{F ∈ pentagon.faces | F.card = 1} = 5 := by decide
  have h2 : #{F ∈ pentagon.faces | F.card = 2} = 5 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2, one_smul, add_assoc]

/-- The output of Lemma 5.1 for the pentagon. -/
noncomputable def pentagonResolution : pentagon.PureResolutionOutput 2 where
  N := 32
  N_pos := by norm_num
  b := fun i => if i = 0 then 40 else if i = 1 then 8 else 0
  numerator := by
    rw [show (Fintype.card (Fin 5)) = 5 from rfl]
    rw [pentagon_sum_card (fun c => C ((2 : ℚ) ^ (2 - c)) * X ^ (5 - c) * (1 - X) ^ c)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, show 2 / 2 + 1 = 2 from rfl]
    simp only [nsmul_eq_mul, map_pow, map_ofNat, Nat.cast_ofNat]
    norm_num
    have h40 : (C (40 : ℚ) : ℚ[X]) = C 8 * 5 := by
      rw [show (40 : ℚ) = 8 * 5 by norm_num, C_mul,
        show (C (5 : ℚ) : ℚ[X]) = 5 from map_ofNat C 5]
    rw [h40]
    ring

/-- The output of Lemma 5.2 for the pentagon (only `j = 1` is non-trivial). -/
theorem pentagonPositivity : FinComplex.PositivityOutput 2 pentagonResolution.b where
  hyper := by
    intro j hj
    rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
    · refine ⟨16, ?_⟩
      simp [pentagonResolution, Finset.sum_range_succ]
      norm_num
    · refine ⟨0, ?_⟩
      simp only [show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
      have h0 : ∏ a ∈ range j, (2 * (0 - a)) = 0 :=
        Finset.prod_eq_zero (i := 0) (Finset.mem_range.mpr (by omega)) (by simp)
      have h1 : ∏ a ∈ range j, (2 * (1 - a)) = 0 :=
        Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by simp)
      rw [h0, h1]
      simp

/-- The paper's formula returns `γ₁(pentagon) = 1`. -/
theorem pentagon_gamma_one : pentagon.gamma 2 1 = 1 := by
  rw [FinComplex.gamma_formula (d := 2) (fun F hF => pentagon_card_le F hF) (by decide)
    pentagonResolution 1 (by norm_num)]
  simp [pentagonResolution, Finset.sum_range_succ]
  norm_num

/-- The hypothesis bundle of Theorem 1.1 is inhabited for the pentagon. -/
noncomputable def pentagonInputs : pentagon.GalSingerInputs 2 :=
  ⟨pentagonResolution, pentagonPositivity⟩

/-! ### Consistency witness for the link comparison

The link of vertex `0` in the pentagon is two points `{1}, {4}` (rank `1`).  With
`N₀ = 32`, the link resolution has `N₀/2 = 16` and `b = (16)`, the pentagon's has
`a + b = (40, 8)`, and (`eq:betti`) forces `o = (0, 8, 0, …)`.
The link-difference formula gives `N₀(γ₁(X) - γ₁(L))/4 = o₁ = 8`. -/

/-- The link of vertex `0` in the pentagon, as a complex on `Fin 5`. -/
def pentagonLink : FinComplex (Fin 5) where
  faces := (Finset.univ : Finset (Finset (Fin 5))).filter fun F =>
    F.card = 0 ∨ F = {1} ∨ F = {4}
  empty_mem := by decide
  down_closed := by decide

theorem pentagonLink_sum_card {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ F ∈ pentagonLink.faces, g F.card = g 0 + 2 • g 1 := by
  rw [Finset.sum_comp]
  have himg : pentagonLink.faces.image Finset.card = {0, 1} := by decide
  rw [himg]
  have h0 : #{F ∈ pentagonLink.faces | F.card = 0} = 1 := by decide
  have h1 : #{F ∈ pentagonLink.faces | F.card = 1} = 2 := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, one_smul]

/-- The link's pure-resolution output: `N = 16`, `b₀ = 16`. -/
noncomputable def pentagonLinkResolution : pentagonLink.PureResolutionOutput 1 where
  N := 16
  N_pos := by norm_num
  b := fun i => if i = 0 then 16 else 0
  numerator := by
    rw [show (Fintype.card (Fin 5)) = 5 from rfl]
    rw [pentagonLink_sum_card (fun c => C ((2 : ℚ) ^ (1 - c)) * X ^ (5 - c) * (1 - X) ^ c)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, show 1 / 2 + 1 = 1 from rfl]
    simp only [nsmul_eq_mul, map_pow, map_ofNat, Nat.cast_ofNat]
    norm_num
    have h16 : (C (16 : ℚ) : ℚ[X]) = 16 := map_ofNat C 16
    have h8 : (C (8 : ℚ) : ℚ[X]) = 8 := map_ofNat C 8
    rw [h16, h8]
    ring

/-- The inputs of the link comparison are inhabited for the pentagon. -/
noncomputable def pentagonLinkInputs : pentagon.LinkInputs pentagonLink 2 where
  RX := pentagonResolution
  RL := pentagonLinkResolution
  hN := by simp [pentagonResolution, pentagonLinkResolution]; norm_num
  RL_vanish := fun i hi => by
    simp only [pentagonLinkResolution]
    rw [if_neg (by omega)]
  o := fun i => if i = 1 then 8 else 0
  o_zero := by simp
  betti := fun i => by
    simp only [pentagonResolution, pentagonLinkResolution]
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
    · norm_num
    · norm_num
    · simp [show i ≠ 0 by omega, show i ≠ 1 by omega]
  o_vanish := fun i hi => by
    show (if i = 1 then (8 : ℚ) else 0) = 0
    rw [if_neg (by omega)]
  positive := fun h => by
    simp only [show 2 / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · norm_num
    · rw [Nat.choose_eq_zero_of_lt hh]
      norm_num

/-- `γ₁(link) = 0 ≤ γ₁(pentagon) = 1`, via `link_gamma_le`. -/
theorem pentagon_link_gamma_le (h : ℕ) : pentagonLink.gamma 1 h ≤ pentagon.gamma 2 h :=
  FinComplex.link_gamma_le (d := 2) (fun F hF => pentagon_card_le F hF)
    (by decide) (by decide) pentagonLinkInputs h

end GalSinger
