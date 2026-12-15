module
public import GrowthGap.FiniteDiameterStatement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Factorization.Basic

/-! Inheritance by sections, and prime divisors of element orders. -/

@[expose] public noncomputable section
namespace BGT
open Subgroup

variable {G F : Type} [Group G] [Group F] {b : ℕ}

namespace SmallSections

theorem image (h : SmallSections G b) {q : G →* F} (sur : Function.Surjective q) :
    SmallSections F b := by
  intro H T _ _ f sf
  exact h _ _ (f.comp (q.subgroupComap H)) (sf.comp (q.subgroupComap_surjective H sur))

theorem inject (h : SmallSections G b) {q : F →* G} (inj : Function.Injective q) :
    SmallSections F b := by
  intro H T _ _ f sf
  let e := H.equivMapOfInjective q inj
  exact h _ _ (f.comp e.symm.toMonoidHom) (sf.comp e.symm.surjective)

theorem sub (h : SmallSections G b) (H : Subgroup G) : SmallSections H b :=
  h.inject H.subtype_injective

theorem size (h : SmallSections G b) (H : Subgroup G) [IsSimpleGroup H] :
    Nat.card H ≤ b :=
  h H H (MonoidHom.id H) Function.surjective_id

theorem prime [Finite G] (h : SmallSections G b) {p : ℕ} (a : p.Prime)
    {g : G} (d : p ∣ orderOf g) : p ≤ b := by
  let x := g^(orderOf g/p)
  have size : Nat.card (zpowers x) = p :=
    (Nat.card_zpowers x).trans (orderOf_pow_orderOf_div (orderOf_pos g).ne' d)
  let : Fact p.Prime := ⟨a⟩
  let : IsSimpleGroup (zpowers x) := isSimpleGroup_of_prime_card size
  exact size.ge.trans (h.size _)

end SmallSections

namespace Diameter

omit [Group G] in
theorem count [Finite G] (S : Finset G) : S.card ≤ Nat.card G := by
  have cap := Nat.card_le_card_of_injective (fun z : ↥S => z.val) Subtype.val_injective
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at cap

theorem index_le [Finite G] (H J : Subgroup G) : H.relIndex J ≤ H.index := by
  have ne : H.relIndex ⊤ ≠ 0 := by
    rw [relIndex_top_right,index_eq_card]
    exact Nat.card_pos.ne'
  exact (relIndex_le_of_le_right (show J ≤ (⊤ : Subgroup G) from le_top) ne).trans_eq
    (relIndex_top_right _)

def Detected (G : Type) [Group G] (s : ℕ) :=
  ∀ x : G, x ≠ 1 → ∃ H : Subgroup G, H.index ≤ s ∧ x ∉ H

end Diameter
end BGT
