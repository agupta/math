module
public import GrowthGap.LogSquaredGapStatement
public import GrowthGap.SquareReal

/-! The single-radius log-squared growth gap and two quantitative
consequences. No residual or solvability hypotheses are used. -/

@[expose] public section
namespace BGT
open Finset Gap Gap.Squared
open scoped Pointwise

theorem logSquaredGrowthGap : LogSquaredGrowthGap := by
  intro G inst dec S one sym top R big vol
  rcases Squared.cases ⟨one,sym⟩ top big vol with all | ⟨n,v,_⟩
  · have : Finite G := finite_ball all
    exact ⟨⊥,inferInstance,inferInstance⟩
  exact v.generated top

theorem logSquaredGrowthRank : LogSquaredGrowthRank := by
  intro G inst dec S one sym top R big vol
  rcases Squared.cases ⟨one,sym⟩ top big vol with all | ⟨n,v,_,up,_⟩
  · have : Finite G := finite_ball all
    refine ⟨∅,?_,fun _ _ => inferInstance⟩
    rw [card_empty,Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast big)) (by positivity)
  obtain ⟨T,_,size,fi⟩ := v.discrete.1
  change gen S = ⊤ at top
  rw [top] at fi
  exact ⟨T,(Nat.cast_le.mpr size).trans up,fun p hp => (fi p hp).finiteIndex⟩

theorem logSquaredGrowthDiameter : LogSquaredGrowthDiameter := by
  intro G inst dec S one sym top R big vol orders
  rcases Squared.cases ⟨one,sym⟩ top big vol with all | ⟨n,v,rad,_,ord⟩
  · exact all
  have b : ShortOrders (S^(width (base n))) (2^n) := by
    intro x hx
    obtain ⟨p,hp,len,eq⟩ := orders _ (v.s.pad hx ((width_le _).trans rad))
    exact ⟨p,hp,Nat.cast_le.mp (len.trans ord),eq⟩
  change gen S = ⊤ at top
  exact fun x => v.s.pad (safe n v.s v.cap b x (by rw [top]; trivial)) rad

end BGT
