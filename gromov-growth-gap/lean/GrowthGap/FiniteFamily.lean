module
public import GrowthGap.FiniteAtom

/-! Orbits of commuting minimal normal subgroups. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Finset Subgroup Gap Classical

variable {G : Type} [Group G] {U A B N J K V : Subgroup G} {g : G}

theorem stable_of_turn (h : ∀ g ∈ U, turn g A ≤ A) : U ≤ (Subgroup.normalizer A) := by
  intro g hg
  apply turn_eq.mp
  apply le_antisymm (h g hg)
  have e := turn_mono (g := g) (h g⁻¹ (U.inv_mem hg))
  rwa [← turn_mul,mul_inv_cancel,turn_id] at e

theorem stable_centralizer (h : U ≤ (Subgroup.normalizer A)) :
    U ≤ (Subgroup.normalizer (centralizer (A : Set G))) := by
  apply stable_of_turn
  intro g hg
  have t : turn g (centralizer A) ≤ centralizer (turn g A : Set G) :=
    map_centralizer_le_centralizer_image _ _
  rwa [turn_eq.mpr (h hg)] at t

theorem Atom.center (a : Atom U A) (non : ⁅A,A⁆ ≠ ⊥) :
    A ⊓ centralizer A = ⊥ := by
  apply (a.small _ inf_le_left (norm_inf a.norm (stable_centralizer a.norm))).resolve_right
  exact fun e => non (commutator_eq_bot_iff_le_centralizer.mpr (inf_eq_left.mp e))

def total (L : Finset (Subgroup G)) : Subgroup G := L.sup id

variable {L : Finset (Subgroup G)}

theorem include_total (h : A ∈ L) : A ≤ total L := Finset.le_sup (f := id) h

theorem total_le : total L ≤ A ↔ ∀ B ∈ L, B ≤ A := Finset.sup_le_iff

theorem total_insert (A : Subgroup G) (L : Finset (Subgroup G)) :
    total (insert A L) = A ⊔ total L := sup_insert

theorem turn_total_le (h : ∀ B ∈ L, turn g B ≤ A) : turn g (total L) ≤ A := by
  rw [turn,map_le_iff_le_comap,total_le]
  exact fun B e => map_le_iff_le_comap.mp (h B e)

variable [Finite G]

def family (U A : Subgroup G) : Finset (Subgroup G) :=
  letI := Fintype.ofFinite ↥U
  Finset.univ.image (fun g : U => turn g.val A)

theorem mem_family : B ∈ family U A ↔ ∃ g ∈ U, turn g A = B := by
  letI := Fintype.ofFinite ↥U
  constructor
  · intro h
    obtain ⟨g,_,e⟩ := mem_image.mp h
    exact ⟨_,g.property,e⟩
  rintro ⟨g,hg,rfl⟩
  exact mem_image.mpr ⟨⟨g,hg⟩,mem_univ _,rfl⟩

theorem own (U A : Subgroup G) : A ∈ family U A :=
  mem_family.mpr ⟨1,U.one_mem,turn_id A⟩

theorem family_norm (U A : Subgroup G) : U ≤ (Subgroup.normalizer (total (family U A))) := by
  apply stable_of_turn
  intro g hg
  apply turn_total_le
  intro B h
  obtain ⟨x,hx,rfl⟩ := mem_family.mp h
  exact include_total (mem_family.mpr ⟨_,U.mul_mem hg hx,turn_mul g x A⟩)

theorem family_le (h : A ≤ N) (n : U ≤ (Subgroup.normalizer N)) : total (family U A) ≤ N := by
  refine total_le.mpr ?_
  intro B hB
  obtain ⟨x,hx,rfl⟩ := mem_family.mp hB
  exact (turn_mono h).trans (turn_eq.mpr (n hx)).le

theorem Atom.cover (a : Atom U N) (le : A ≤ N) (ne : A ≠ ⊥) : total (family U A) = N :=
  (a.small _ (family_le le a.norm) (family_norm U A)).resolve_left
    (fun e => ne (eq_bot_iff.mpr ((include_total (own U A)).trans e.le)))

theorem family_atom (n : U ≤ (Subgroup.normalizer V)) (a : Atom V A) (e : B ∈ family U A) : Atom V B := by
  obtain ⟨x,hx,rfl⟩ := mem_family.mp e
  exact a.conjugate (n hx)

theorem family_card (h : B ∈ family U A) : Nat.card B = Nat.card A := by
  obtain ⟨x,_,rfl⟩ := mem_family.mp h
  exact turn_card _ _

theorem Atom.piece (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥)
    (n : U ≤ (Subgroup.normalizer V)) (b : Atom V A) (le : A ≤ N) : ⁅A,A⁆ ≠ ⊥ := by
  intro zero
  have ac : A ≤ centralizer N := by
    apply le_centralizer_iff.mpr
    rw [← a.cover le b.ne]
    apply total_le.mpr
    intro B h
    by_cases e : B = A
    · exact e.symm ▸ commutator_eq_bot_iff_le_centralizer.mp zero
    exact (family_atom n b h).commute b e
  have sub : A ≤ N ⊓ centralizer N := le_inf le ac
  exact b.ne (eq_bot_iff.mpr (sub.trans (a.center non).le))

end BGT.Diameter
