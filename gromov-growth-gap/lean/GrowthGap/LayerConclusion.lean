module
public import GrowthGap.LayerTower
public import GrowthGap.SeriesGap
public import GrowthGap.RelativeImage

/-! The quotient by the short perfect subgroup is virtually nilpotent.
The same is true of G if the perfect subgroup is finite. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Finset Gap Classical
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] [DecidableEq G] [DecidableEq F] {S : Finset G}
  {m : ℕ}

namespace Slow
variable (s : Slow S m)
include s

theorem image (q : G →* F) (sur : Function.Surjective q) : Slow (S.image q) m := by
  refine ⟨alpha_image q s.alphabet,?_,s.pos,?_⟩
  · rw [gen_image,s.top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
  rw [← image_pow]
  exact card_image_le.trans_lt s.cap

theorem rel : (S^(100*length m*m^3)).card < 2^m*(S^length m).card :=
  (s.smaller (radius_series s.pos)).trans_le
    (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ⟨1,one_mem_pow s.alphabet.unit⟩))

theorem inside {i : ℕ} (le : i ≤ limit m) :
    GeneratedInside (S^(2*length m)) (Subgroup.derivedSeries G i) := by
  obtain ⟨T,_,sub,e⟩ := s.short le
  exact ⟨T,sub.trans (pow_subset_pow_right s.alphabet.unit (by omega)),e⟩

theorem climb {i : ℕ} (le : i ≤ limit m)
    (chain : ∃ k, ShortSeries (S^(2*length m)) k (Subgroup.derivedSeries G i)) :
    ∃ k, ShortSeries (S^(2*length m)) k (⊤ : Subgroup G) := by
  induction i with
  | zero => exact chain
  | succ i ih =>
    obtain ⟨_,ch⟩ := chain
    have low := Nat.le_of_succ_le le
    exact ih low (series_step (Subgroup.derivedSeries_antitone G (Nat.le_succ i)) (Or.inr le_rfl) ch
      (s.inside le) (s.inside low))

theorem finite_end (fin : Finite (Subgroup.derivedSeries G (limit m))) :
    PowerRank (⊤ : Subgroup G) m ∧ Virtual (⊤ : Subgroup G) := by
  have start : FiniteDown (Subgroup.derivedSeries G (limit m)) := ⟨0,fin⟩
  obtain ⟨T,sub,e⟩ := s.inside (le_refl _)
  have ch : ∃ k, ShortSeries (S^(2*length m)) k (Subgroup.derivedSeries G (limit m)) := by
    rw [← e] at start ⊢
    exact ⟨_,.start sub start⟩
  obtain ⟨_,a⟩ := s.climb le_rfl ch
  exact series_bound s.alphabet s.pos s.rel a

theorem quotient :
    ∃ N : Subgroup (G ⧸ Subgroup.derivedSeries G (limit m)), N.FiniteIndex ∧ Group.IsNilpotent N := by
  let D := Subgroup.derivedSeries G (limit m)
  let q := QuotientGroup.mk' D
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective D
  have eq : Subgroup.derivedSeries (G ⧸ D) (limit m) = ⊥ := by
    rw [← Subgroup.map_derivedSeries_eq sur,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  have fin : Finite (Subgroup.derivedSeries (G ⧸ D) (limit m)) := by rw [eq]; infer_instance
  obtain ⟨_,N,_,h,n⟩ := (s.image q sur).finite_end fin
  exact ⟨N,h.finiteIndex,n⟩

end Slow
end BGT.Layers
