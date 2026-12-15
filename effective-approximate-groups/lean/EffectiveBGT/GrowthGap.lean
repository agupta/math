module

public import EffectiveBGT.SubgroupGlobal
public import EffectiveBGT.GrowthCover
public import EffectiveBGT.GrowthScale
public import Mathlib.Analysis.Complex.ExponentialBounds
public import EffectiveBGT.GrowthStatement

@[expose] public section


namespace BGT.Balls
open scoped Pointwise
open Classical Finset
variable {G : Type} [Group G]

theorem descend_index (U : Subgroup G) (fi : U.FiniteIndex)
    (H : Subgroup U) (fh : H.FiniteIndex) (nil : Group.IsNilpotent H) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  refine ⟨H.map U.subtype,?_,Group.nilpotent_of_mulEquiv (H.equivMapOfInjective _ U.subtype_injective)⟩
  rw [Subgroup.finiteIndex_iff,Subgroup.index_map_subtype]
  exact mul_ne_zero fh.index_ne_zero fi.index_ne_zero

variable [DecidableEq G] {S : Finset G}

theorem finite_at_scale (one : (1:G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
    (gen : Subgroup.closure (S:Set G) = ⊤)
    {t : ℕ} {K : ℝ} (growth : ((S^(5*t)).card:ℝ) ≤ K * (S^t).card)
    (hk : 2 ≤ ⌊K⌋₊) (few : (2:ℕ)^((⌊K⌋₊)^529) < t) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  let k := ⌊K⌋₊
  have b : (((S^t)^5).card:ℝ) ≤ K * (S^t).card := by
    rw [← pow_mul,Nat.mul_comm t 5]
    exact growth
  obtain ⟨X,s,c,a⟩ := centers (one_mem_pow one) (symmetric sym t) b
  have sub : X ⊆ ((S^t)^2)^3 := by
    rw [← pow_mul]
    exact s.trans (pow_subset_pow_right (one_mem_pow one) (by decide : 4 ≤ 2*3))
  have cov : ((S^t)^2)^2 ⊆ X*(S^t)^2 := by rw [← pow_mul]; exact a
  have pos : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from le_trans (by decide : 1 ≤ 2) hk)
  obtain ⟨U,_,_,_,⟨H,fh,nil⟩,_,_,_,_,small⟩ := covered_structure k pos G ((S^t)^2)
    (one_mem_pow (one_mem_pow one)) (symmetric (symmetric sym t) 2)
    ⟨X,sub,Nat.cast_le.mpr c,cov⟩
  apply descend_index U _ H fh nil
  by_contra inf
  have keq : max 2 ⌈(k:ℝ)⌉₊ = ⌊K⌋₊ := by rw [Nat.ceil_natCast]; exact max_eq_right hk
  have cost := small.trans_eq (congrArg (fun m : ℕ => (2:ℕ)^(m^529)) keq)
  have large := coset_growth one sym gen U inf (t*2)
  rw [pow_mul] at large
  exact not_lt_of_ge (show t ≤ t*2+1 by omega) (lt_of_le_of_lt (large.trans cost) few)

theorem large_growth (one : (1:G) ∈ S) (sym : ∀ x ∈ S, x⁻¹ ∈ S)
    (gen : Subgroup.closure (S:Set G) = ⊤) {R : ℕ} (big : 16 ≤ R)
    {d : ℝ} (hd : 1/2 < d) (eq : 866*d = Real.log (Real.log R))
    (bound : ((S^R).card:ℝ) ≤ (R:ℝ)^d * S.card) :
    ∃ V : Subgroup G, V.FiniteIndex ∧ Group.IsNilpotent V := by
  obtain ⟨n,q,np,qp,room,enough,few⟩ := scales big hd eq
  have b := bound.trans (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg _))
  obtain ⟨t,nt,slow⟩ := pigeonhole one (Real.exp_pos _).le np qp room b
  exact finite_at_scale one sym gen slow (parameter hd).1 (few.trans_le nt)

end BGT.Balls

namespace BGT
open scoped Pointwise

/-- Corollary 1.4. The growth assumption is needed at just one integer radius. -/
theorem corollary14Sharp : Corollary14Sharp := by
  intro G inst dec S one sym gen R big bound
  let d := (1:ℝ)/866 * Real.log (Real.log R)
  rcases le_or_gt d (1/2) with low | high
  · have : Finite G := Balls.small_growth one sym gen big low bound
    exact ⟨⊥,inferInstance,inferInstance⟩
  apply Balls.large_growth one sym gen big high _ bound
  unfold d
  ring

theorem corollary14 : Corollary14 := by
  intro G inst dec S one sym gen R big bound
  apply corollary14Sharp G S one sym gen R big
  have r : 16 ≤ (R:ℝ) := by exact_mod_cast big
  have logR : 1 ≤ Real.log (R:ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg logR)

end BGT
