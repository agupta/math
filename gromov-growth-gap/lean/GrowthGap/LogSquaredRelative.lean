module
public import GrowthGap.LogSquaredRelativeStatement
public import GrowthGap.WideReal

/-! No restriction on the size of the original generating set. -/

@[expose] public section
namespace BGT
open Finset Gap Gap.Squared
open scoped Pointwise

theorem logSquaredGrowthRelative : LogSquaredGrowthRelative := by
  intro G inst dec S one sym top R big vol
  rcases wide_cases ⟨one,sym⟩ top big vol with fin | ⟨n,v,_⟩
  · exact ⟨⊥,inferInstance,inferInstance⟩
  obtain ⟨H,_,fi,nil⟩ := (v.discrete top).2
  exact ⟨H,fi.finiteIndex,nil⟩

theorem logSquaredRelativeRank : LogSquaredRelativeRank := by
  intro G inst dec S one sym top R big vol
  rcases wide_cases ⟨one,sym⟩ top big vol with fin | ⟨n,v,up⟩
  · refine ⟨∅,?_,fun _ _ => inferInstance⟩
    rw [card_empty,Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))) (by positivity)
  obtain ⟨T,_,size,fi⟩ := (v.discrete top).1
  exact ⟨T,(Nat.cast_le.mpr size).trans up,fun p hp => (fi p hp).finiteIndex⟩

end BGT
