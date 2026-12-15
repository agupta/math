module
public import GrowthGap.SectionGap

/-! Testing simple sections by taking a minimal subgroup surjecting
onto a given simple group. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Subgroup Classical

variable {G T : Type} [Group G] [Group T] {b : ℕ}

def Blind (H : Type) [Group H] (b : ℕ) :=
  ∀ (F : Type) [Group F] [Finite F] (q : H →* F), Nat.card F ≤ b → ∀ g, q g = 1

theorem minimal_image [Finite G] [IsSimpleGroup T] (le : b < Nat.card T)
    {U : Subgroup G} {q : U →* T} (onto : Function.Surjective q) :
    ∃ H : Subgroup G, Blind H b ∧ H ≠ ⊥ := by
  have ex : ∃ n : ℕ, ∃ (H : Subgroup G) (f : H →* T), Function.Surjective f ∧ Nat.card H = n :=
    ⟨_,U,q,onto,rfl⟩
  obtain ⟨H,f,sur,e⟩ := Nat.find_spec ex
  have ne : H ≠ ⊥ := by
    intro eq
    obtain ⟨y,ne⟩ := exists_ne (1 : T)
    obtain ⟨x,rfl⟩ := sur y
    have mem := mem_bot.mp (eq.le x.property)
    exact ne ((congrArg f (show x = 1 from Subtype.ext mem)).trans f.map_one)
  refine ⟨H,?_,ne⟩
  intro F _ _ u size x
  by_contra v
  have nz : u.ker ≠ ⊤ := fun e => v (MonoidHom.mem_ker.mp (show x ∈ u.ker by rw [e]; trivial))
  haveI : (u.ker.map f).Normal := (show u.ker.Normal from inferInstance).map f sur
  rcases (show (u.ker.map f).Normal from inferInstance).eq_bot_or_eq_top with h|h
  · have s : SmallSections F b := by
      intro A Z _ _ t r
      exact (Nat.card_le_card_of_surjective t r).trans (A.card_le_card_group.trans size)
    have bound := factor_sections u.rangeRestrict_surjective sur
      (by rw [MonoidHom.ker_rangeRestrict]; exact (Subgroup.map_eq_bot_iff _).mp h) (s.sub u.range)
    have all : Function.Surjective (⊤ : Subgroup T).subtype :=
      fun z => ⟨⟨z,mem_top _⟩,rfl⟩
    exact le.not_ge (bound _ T _ all)
  have incl : Function.Surjective (f.comp u.ker.subtype) := by
    intro y
    obtain ⟨z,m,eq⟩ := (show y ∈ u.ker.map f by rw [h]; trivial)
    exact ⟨⟨z,m⟩,eq⟩
  let i := u.ker.equivMapOfInjective H.subtype H.subtype_injective
  have low := Nat.find_min' ex ⟨_,(f.comp u.ker.subtype).comp i.symm.toMonoidHom,
    incl.comp i.symm.surjective,(Nat.card_congr i.toEquiv).symm⟩
  have high := LinearLength.double_of_lt (lt_top_iff_ne_top.mpr nz)
  rw [Subgroup.card_top] at high
  have p : 0 < Nat.card u.ker := Nat.card_pos
  omega

theorem sections_of_test [Finite G]
    (test : ∀ H : Subgroup G, Blind H b → H = ⊥) : SmallSections G b := by
  intro U T _ _ f sur
  by_contra! h
  obtain ⟨H,t,v⟩ := minimal_image h sur
  exact v (test H t)

end BGT.Factors
