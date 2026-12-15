module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.PowerBasis
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Two packing costs in operator norm. A family of contractions in
dimension d costs O(d²) bits. Powers of a single contraction cost O(d)
bits by reduction modulo the characteristic polynomial. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Metric Module MeasureTheory
open scoped ENNReal

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {d m : ℕ}

/-- The disjoint-ball argument works in any norm and includes dimension zero. -/
theorem norm_packing (s : Finset I) (f : I → E) (small : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/1000 ≤ ‖f i - f j‖) :
    s.card ≤ 2^(16*finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let a : ℝ := 1/2000
  have ap : 0 < a := by norm_num [a]
  have dis : Set.PairwiseDisjoint (↑s) (fun i => ball (f i) a) := by
    intro i hi j hj ne
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    exact (by norm_num [a] : a+a ≤ 1/1000).trans (sep _ hi _ hj ne)
  have sub : (⋃ i ∈ s, ball (f i) a) ⊆ ball (0 : E) (2^16*a) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    exact (add_le_add_right (small i hi) a).trans (by norm_num [a])
  have b := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset dis (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos 0 (by norm_num : (0:ℝ) < 2^16)] at b
  simp only [μ.addHaar_ball_center,Finset.sum_const,nsmul_eq_mul] at b
  have c := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ ap).ne'
    measure_ball_lt_top.ne).mp b
  have e := ENNReal.toReal_le_of_le_ofReal (by positivity) c
  rw [pow_mul]
  exact_mod_cast e

theorem end_dim : finrank ℝ (E →L[ℝ] E) = (finrank ℝ E)^2 := by
  rw [← (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E).finrank_eq,
    Module.finrank_linearMap,sq]

open Polynomial in
theorem power_space (T : E →L[ℝ] E) :
    ∃ V : Submodule ℝ (E →L[ℝ] E), finrank ℝ V ≤ finrank ℝ E ∧ ∀ i : ℕ, T^i ∈ V := by
  let L : Module.End ℝ E := T.toLinearMap
  let f := fun i : Fin (finrank ℝ E) => L^i.val
  let V := Submodule.span ℝ (Set.range f)
  let e : (E →ₗ[ℝ] E) ≃ₗ[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
  refine ⟨V.map e.toLinearMap,(Submodule.finrank_map_le _ _).trans ?_,fun i => ?_⟩
  · exact (finrank_range_le_card (R := ℝ) f).trans (Fintype.card_fin _).le
  have powmem : L^i ∈ V := by
    apply PowerBasis.mem_span_pow'.mpr
    refine ⟨_,?_,L.pow_eq_aeval_mod_charpoly i⟩
    exact (degree_modByMonic_lt _ L.charpoly_monic).trans_le
      (L.charpoly.degree_le_natDegree.trans_eq (congrArg _ L.charpoly_natDegree))
  refine ⟨L^i,powmem,?_⟩
  ext x
  change (L^i) x = (T^i) x
  rw [FunLike.coe_pow_eq_iterate,FunLike.coe_pow_eq_iterate]
  rfl

omit [FiniteDimensional ℝ E] in
theorem contraction_power (T : E →L[ℝ] E) (short : ‖T‖ ≤ 1) (i : ℕ) :
    ‖T^i‖ ≤ 1 := by
  induction i with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ i ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans short)

/-- Two powers agree up to a fixed error with a number of trials
exponential in dimension. No invariant lattice or exact orthogonality
is needed. -/
theorem close_powers (T : E →L[ℝ] E) (short : ‖T‖ ≤ 1)
    (budget : 2^(16*finrank ℝ E) ≤ m) :
    ∃ i j : ℕ, i < j ∧ j ≤ m ∧ ‖T^i - T^j‖ ≤ 1/1000 := by
  obtain ⟨V,dim,mem⟩ := power_space T
  let f := fun i => (⟨T^i,mem i⟩ : V)
  by_contra! h
  have sep (i) (hi : i ∈ Finset.range (m+1)) (j) (hj : j ∈ Finset.range (m+1)) (ne : i ≠ j) :
      1/1000 ≤ ‖f i - f j‖ := by
    rw [Finset.mem_range] at hi hj
    change 1/1000 ≤ ‖T^i - T^j‖
    rcases lt_or_gt_of_ne ne with a|a
    · exact (h i j a (by omega)).le
    rw [norm_sub_rev]
    exact (h j i a (by omega)).le
  have bound := (norm_packing _ f (fun i _ => contraction_power T short i) sep).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 16 dim)).trans budget)
  rw [Finset.card_range] at bound
  omega

end BGT.Walks
