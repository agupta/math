module
public import GrowthGap.FiniteInner

/-! Splitting a minimal normal subgroup using the core of a maximal
subgroup containing one component stabilizer. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Finset Subgroup Classical

variable {G : Type} [Group G] {U A B N J K V : Subgroup G} {L : Subgroup U}

theorem same_turn {x y : G} (e : turn x A = turn y A) : x⁻¹*y ∈ (Subgroup.normalizer A) := by
  apply turn_eq.mp
  rw [turn_mul,← e,turn_inv]

theorem part_map (K : Subgroup U) [K.Normal] : Part U (K.map U.subtype) := by
  have t := K.le_normalizer_map U.subtype
  rw [normalizer_eq_top,← MonoidHom.range_eq_map,range_subtype] at t
  exact ⟨Subgroup.map_subtype_le K,t⟩

theorem Part.to_subgroup (p : Part U A) : (A.subgroupOf U).Normal :=
  (normal_subgroupOf_iff_le_normalizer p.le).mpr p.norm

theorem Part.into_core (p : Part U N) (i : N.subgroupOf U ≤ L) :
    N ≤ L.normalCore.map U.subtype := by
  haveI := p.to_subgroup
  exact (map_subgroupOf_eq_of_le p.le).ge.trans (Subgroup.map_mono (normal_le_normalCore.mpr i))

variable [Finite G]

theorem index_family (h : (Subgroup.normalizer A).subgroupOf U ≤ L) :
    L.index ≤ (family U A).card := by
  let f : (↥U ⧸ L) → ↥(family U A) := fun c =>
    ⟨turn c.out.val A,mem_family.mpr ⟨_,c.out.property,rfl⟩⟩
  have inj : Function.Injective f := by
    intro x y he
    have e : turn x.out.val A = turn y.out.val A := congrArg Subtype.val he
    have m : x.out⁻¹*y.out ∈ L := h (same_turn e)
    exact (QuotientGroup.out_eq' x).symm.trans ((QuotientGroup.eq.mpr m).trans
      (QuotientGroup.out_eq' y))
  have size := Nat.card_le_card_of_injective f inj
  rwa [← index_eq_card,Nat.card_eq_fintype_card,Fintype.card_coe] at size

theorem away (n : U ≤ (Subgroup.normalizer N)) (j : Atom N J)
    (h : (Subgroup.normalizer J).subgroupOf U ≤ L) (sub : V ≤ L.map U.subtype)
    {x : U} (out : x ∉ L) :
    turn x.val (total (family V J)) ≤ centralizer (total (family V J) : Set G) := by
  apply turn_total_le
  intro B b
  obtain ⟨v,hv,rfl⟩ := mem_family.mp b
  obtain ⟨u,hu,rfl⟩ := sub hv
  rw [← turn_mul]
  apply le_centralizer_iff.mpr
  apply total_le.mpr
  intro C c
  obtain ⟨w,hw,rfl⟩ := mem_family.mp c
  obtain ⟨z,hz,rfl⟩ := sub hw
  apply (j.conjugate (n z.property)).commute (j.conjugate (n (U.mul_mem x.property u.property)))
  intro e
  have m : z⁻¹*(x*u) ∈ L := h (same_turn e)
  exact out ((L.mul_mem_cancel_right hu).mp ((L.mul_mem_cancel_left (L.inv_mem hz)).mp m))

theorem split_core (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥) (j : Atom N J)
    (h : (Subgroup.normalizer J).subgroupOf U ≤ L) (v : Part U V) (incl : N ≤ V)
    (sub : V ≤ L.map U.subtype) :
    ∃ A, Atom V A ∧ A ≤ N ∧ L.index ≤ (family U A).card := by
  let D := total (family V J)
  have dn : D ≤ N := family_le j.le (v.le.trans a.norm)
  have nz : D ≠ ⊥ := fun e => j.ne (eq_bot_iff.mpr ((include_total (own V J)).trans e.le))
  obtain ⟨A,t,l⟩ := get_atom (U := V) (N := D) ⟨dn.trans incl,family_norm V J⟩ nz
  have u := a.piece non v.norm t (l.trans dn)
  refine ⟨_,t,l.trans dn,index_family ?_⟩
  intro x hx
  by_contra out
  have bound := (turn_mono l).trans (away a.norm j h sub out)
  have e : turn x.val A = A := turn_eq.mpr hx
  exact u (commutator_eq_bot_iff_le_centralizer.mpr
    (e.ge.trans (bound.trans (centralizer_le (show (A : Set G) ⊆ D from l)))))

theorem split (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥) (no : ¬IsSimpleGroup N) :
    ∃ (L : Subgroup U) (A : Subgroup G), IsCoatom L ∧
      Atom (L.normalCore.map U.subtype) A ∧ A ≤ N ∧ L.index ≤ (family U A).card := by
  obtain ⟨J,t,_⟩ := get_atom (U := N) (N := N) ⟨le_rfl,le_normalizer⟩ a.ne
  have lt : (Subgroup.normalizer J).subgroupOf U ≠ ⊤ := by
    intro e
    have eq := (a.small J t.le (subgroupOf_eq_top.mp e)).resolve_left t.ne
    subst J
    exact no t.simple
  obtain ⟨L,max,h⟩ := ((isCoatomic_iff _).mp inferInstance
    ((Subgroup.normalizer J).subgroupOf U)).resolve_left lt
  have le : N.subgroupOf U ≤ L := fun _ hx => h (t.norm hx)
  obtain ⟨A,p,l,s⟩ := split_core a non t h (part_map _)
    (a.toPart.into_core le) (Subgroup.map_mono L.normalCore_le)
  exact ⟨L,A,max,p,l,s⟩

end BGT.Diameter
