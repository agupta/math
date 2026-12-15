module
public import GrowthGap.FiniteProducts

/-! Counting cosets in opposite orders of nonabelian direct factors. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Finset Subgroup Classical

variable {G : Type} [Group G] {U A B H K : Subgroup G} {L I J : Finset (Subgroup G)}

theorem Packet.commutes (t : Packet U L) (i : I ⊆ L) (j : J ⊆ L) (d : Disjoint I J) :
    total I ≤ centralizer (total J : Set G) := by
  apply total_le.mpr
  intro M h
  apply le_centralizer_iff.mpr
  apply total_le.mpr
  intro N k
  exact (t _ (j k)).1.commute (t _ (i h)).1 (fun e => disjoint_left.mp d h (e ▸ k))

theorem hidden (a : A ≤ centralizer B) (b : A ≤ centralizer K) (c : B ≤ centralizer K)
    (l : ∀ x ∈ A, ∃ u ∈ B, x*u ∈ H) (r : ∀ x ∈ A, ∃ u ∈ K, x*u ∈ H) :
    ⁅A,A⁆ ≤ H := by
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨u,hu,z⟩ := l x hx
  obtain ⟨v,hv,w⟩ := r y hy
  have p : Commute u y := mem_centralizer_iff.mp (a hy) _ hu
  have q : Commute v x := mem_centralizer_iff.mp (b hx) _ hv
  have e := mem_centralizer_iff.mp (c hu) _ hv
  have h := H.mul_mem (H.mul_mem z w) (H.inv_mem (H.mul_mem w z))
  rw [p.mul_mul_mul_comm,q.mul_mul_mul_comm,e,mul_inv_rev,mul_inv_rev] at h
  rw [commutatorElement_def]
  convert h using 1
  group

variable [Finite G]

def cosets (H A : Subgroup G) : Finset (G ⧸ H) :=
  letI := Fintype.ofFinite ↥A
  univ.image (fun a : A => QuotientGroup.mk a.val)

theorem mem_cosets {z : G ⧸ H} : z ∈ cosets H A ↔ ∃ x ∈ A, QuotientGroup.mk x = z := by
  letI := Fintype.ofFinite ↥A
  constructor
  · intro h
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact ⟨_,x.property,e⟩
  rintro ⟨x,h,rfl⟩
  exact mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩

theorem cosets_mono (H : Subgroup G) (l : A ≤ B) : cosets H A ⊆ cosets H B := by
  intro x hx
  obtain ⟨y,h,rfl⟩ := mem_cosets.mp hx
  exact mem_cosets.mpr ⟨_,l h,rfl⟩

theorem cosets_twice (n : A ≤ centralizer B) {x : G} (hx : x ∈ A)
    (miss : ¬∃ u ∈ B, x*u ∈ H) :
    2*(cosets H B).card ≤ (cosets H (A ⊔ B)).card := by
  let f : G ⧸ H → G ⧸ H := fun z => x • z
  have sub : (cosets H B).image f ⊆ cosets H (A ⊔ B) := by
    intro z h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨u,b,rfl⟩ := mem_cosets.mp hy
    exact mem_cosets.mpr ⟨x*u,(A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) hx)
      ((le_sup_right : B ≤ A ⊔ B) b),rfl⟩
  have sep : Disjoint (cosets H B) ((cosets H B).image f) := by
    apply disjoint_left.mpr
    intro z h k
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    obtain ⟨u,b,rfl⟩ := mem_cosets.mp hy
    obtain ⟨v,c,e⟩ := mem_cosets.mp h
    have mem : v⁻¹*(x*u) ∈ H := QuotientGroup.eq.mp e
    rw [← mul_assoc,mem_centralizer_iff.mp (n hx) _ (B.inv_mem c),mul_assoc] at mem
    exact miss ⟨_,B.mul_mem (B.inv_mem c) b,mem⟩
  have size := card_le_card (union_subset (cosets_mono H (le_sup_right : B ≤ A ⊔ B)) sub)
  rwa [card_union_of_disjoint sep,card_image_of_injective _ (MulAction.injective x),← two_mul] at size

end BGT.Diameter
