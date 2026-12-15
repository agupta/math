module
public import GrowthGap.FactorReal

/-! A one-ball stretched exponential gap for groups separated by
finite groups with bounded simple sections. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Factors
open scoped Pointwise

theorem stretchedSectionObstruction : StretchedSectionObstruction := by
  intro G _ _ S one inv top b R big lo vol bad
  have high : 0 < exponent b := by unfold exponent; positivity
  have cast : (exponent b : ℝ) = ((b:ℝ)+1)^4*10^115 := by
    unfold exponent
    norm_num
  rw [← cast] at vol
  rcases Factors.extract ⟨one,inv⟩ top lo high vol with fin|⟨m,p,fit,cap⟩
  · exact (bad ⟨⊥,inferInstance,inferInstance⟩).elim
  have size := (barrier_radius p b).trans fit
  exact invisible ⟨one,inv⟩ top big p
    ((card_le_card (pow_subset_pow_right one size)).trans_lt cap) bad

theorem stretchedSectionGap : StretchedSectionGap := by
  intro G _ _ S one inv top b big sep R lo vol
  by_contra bad
  obtain ⟨P,_,_,inf,_,kill⟩ :=
    stretchedSectionObstruction G S one inv top b R big lo vol bad
  obtain ⟨x,ne⟩ := exists_ne (1 : P)
  obtain ⟨F,u,fin,q,out,small⟩ := sep x.val (fun h => ne (Subtype.ext h))
  exact kill ⟨F,u,fin,q,fun h => out (MonoidHom.mem_ker.mp (h x.property)),small⟩

end BGT
