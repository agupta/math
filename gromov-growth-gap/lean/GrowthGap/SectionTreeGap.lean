module
public import GrowthGap.SectionTree

/-! Faithful actions on bounded-degree rooted trees. -/

@[expose] public noncomputable section
namespace BGT
open Factors

theorem stretchedTreeGap : StretchedTreeGap := by
  intro G _ _ S one inv top d big X _ root p fix down child stable parent faith
  have two : 2 ≤ d.factorial :=
    (show 2 ≤ Nat.factorial 2 by decide).trans (Nat.factorial_le big)
  apply stretchedSectionGap G S one inv top d.factorial two
  intro g ne
  have t : Branching d root p := ⟨fix,down,child⟩
  have a : Respects G root p := ⟨stable,parent⟩
  obtain ⟨x,out⟩ := faith g ne
  obtain ⟨n,hx⟩ := down x
  let V := a.vertices n
  letI : Finite V := (t.finite n).to_subtype
  let q := MulAction.toPermHom G V
  refine ⟨q.range,inferInstance,inferInstance,q.rangeRestrict,?_,t.sections a n⟩
  intro eq
  have e : q g = 1 := congrArg Subtype.val eq
  exact out (congrArg Subtype.val (DFunLike.congr_fun e (⟨x,hx⟩ : V)))

end BGT
