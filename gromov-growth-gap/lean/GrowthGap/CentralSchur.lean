module
public import GrowthGap.ForestShort

/-! A finite-index kernel can be crossed without any metric estimate on
the quotient. Modulo mixed commutators its image is central. -/

@[expose] public noncomputable section
namespace BGT.Forest
open scoped commutatorElement
open Subgroup Gap Classical

variable {G F : Type} [Group G] [Group F]

theorem central_shift {x y : G} (h : x⁻¹*y ∈ center G) (z : G) : ⁅x,z⁆ = ⁅y,z⁆ := by
  have e := mem_center_iff.mp h z
  rw [commutatorElement_def,commutatorElement_def]
  have r := congrArg (fun t => x*t*y⁻¹) e
  simp only [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel, one_mul] at r
  exact congrArg (fun t => t*z⁻¹) r

theorem finite_commutators {H : Subgroup G} [H.FiniteIndex] {f : G →* F}
    (sur : Function.Surjective f) (c : ∀ x ∈ H, f x ∈ center F) :
    Finite (commutatorSet F) := by
  letI : Finite (G ⧸ H) := finiteIndex_iff_finite_quotient.mp inferInstance
  choose t ht using (QuotientGroup.mk_surjective (s := H))
  have shift (x : G) (y : F) : ⁅f (t (QuotientGroup.mk (s := H) x)),y⁆ = ⁅f x,y⁆ := by
    apply central_shift
    rw [← map_inv,← map_mul]
    exact c _ (QuotientGroup.eq.mp (ht _))
  apply Finite.of_surjective
    (fun p : (G ⧸ H) × (G ⧸ H) =>
      (⟨⁅f (t p.1),f (t p.2)⁆,_,_,rfl⟩ : commutatorSet F))
  rintro ⟨_,u,v,rfl⟩
  obtain ⟨x,rfl⟩ := sur u
  obtain ⟨y,rfl⟩ := sur v
  refine ⟨(QuotientGroup.mk x,QuotientGroup.mk y),Subtype.ext ?_⟩
  change ⁅f (t _),f (t _)⁆ = ⁅f x,f y⁆
  rw [shift,← inv_inj,commutatorElement_inv,commutatorElement_inv,shift]

theorem schur_cover {A B K : Subgroup G} [B.Normal] [(K.subgroupOf A).FiniteIndex]
    (h : ⁅A,K⁆ ≤ B) : Covers B (⁅A,A⁆ ⊔ B) := by
  let q := QuotientGroup.mk' B
  let T := A.map q
  haveI : Finite (commutatorSet T) := by
    apply finite_commutators (H := K.subgroupOf A) (q.subgroupMap_surjective A)
    intro x hx
    apply mem_center_iff.mpr
    rintro ⟨_,y,hy,rfl⟩
    apply Subtype.ext
    change q y * q x.val = q x.val * q y
    rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h (commutator_mem_commutator hy hx))
  let C := ⁅A,A⁆ ⊔ B
  haveI : Finite (q.comp C.subtype).range := by
    have e : B.map q = ⊥ := (B.map_eq_bot_iff).mpr (by rw [show q.ker = B from QuotientGroup.ker_mk' B])
    have u : (⊤ : Subgroup T).map T.subtype = T := by rw [← MonoidHom.range_eq_map,range_subtype]
    rw [MonoidHom.range_comp,range_subtype,show C = ⁅A,A⁆ ⊔ B from rfl,Subgroup.map_sup,e,
      sup_bot_eq,map_commutator]
    change Finite ↥⁅T,T⁆
    have eq : (_root_.commutator T).map T.subtype = ⁅T,T⁆ := by
      rw [_root_.commutator_def,map_commutator,u]
    rw [← eq]
    exact Finite.of_surjective _ (T.subtype.subgroupMap_surjective (_root_.commutator T))
  apply (of_index (finiteIndex_ker (q.comp C.subtype))).mono
  rintro _ ⟨x,hx,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp hx

end BGT.Forest
