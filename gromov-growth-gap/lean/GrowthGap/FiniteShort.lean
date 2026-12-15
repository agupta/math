module
public import GrowthGap.FiniteBlock

/-! Working with quotients of subgroups in the original metric. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Classical
open scoped Pointwise commutatorElement

variable {G F : Type} [Group G] [Group F] {U A : Subgroup G} {r b : ℕ}

theorem quotient_map (f : U →* F) :
    ∃ q : G → F, QuotientOn U (f.ker.map U.subtype) q ∧ ∀ x : U, q x.val = f x := by
  let q (x : G) := if h : x ∈ U then f ⟨x,h⟩ else 1
  have act (x : U) : q x.val = f x := dite_eq_left x.property
  refine ⟨q,⟨?_,?_⟩,act⟩
  · intro x hx y hy
    simp only [q,dite_eq_left (U.mul_mem hx hy),dite_eq_left hx,dite_eq_left hy]
    exact f.map_mul ⟨x,hx⟩ ⟨y,hy⟩
  intro x hx y hy
  let a : U := ⟨x,hx⟩
  let c : U := ⟨y,hy⟩
  change q a.val = q c.val ↔ _
  rw [act,act,eq_comm,MonoidHom.eq_iff]
  constructor
  · intro h
    exact ⟨a⁻¹*c,h,rfl⟩
  rintro ⟨z,hz,e⟩
  exact (show z = a⁻¹*c from Subtype.ext e) ▸ hz

variable [DecidableEq G] {S : Finset G}

theorem cover_of_image (s : Alphabet S) {f : ↥(gen S) →* F} (sur : Function.Surjective f)
    (bound : ∀ [DecidableEq F] (Y : Finset F), Alphabet Y → gen Y = ⊤ → ∀ y : F, y ∈ Y^r) :
    ShortCover (S^r) (f.ker.map (gen S).subtype) (gen S) := by
  obtain ⟨q,h,e⟩ := quotient_map f
  have top : gen (S.image q) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨t,rfl⟩ := sur x
    rw [← e]
    exact h.gen_mem s le_rfl t.property
  intro x hx
  have mem := bound _ (h.alpha s le_rfl) top (q x)
  rw [h.image_pow le_rfl] at mem
  obtain ⟨y,hy,eq⟩ := mem_image.mp mem
  exact ⟨_,hy,(h.eq y (word hy) x hx).mp eq⟩

theorem core_words [Finite G] (s : Alphabet S) (big : 2 ≤ b) (small : SmallSections G b)
    {L : Subgroup ↥(gen S)} (max : IsCoatom L) :
    ∃ Y ⊆ S^(2*L.index^primCost b+1), Alphabet Y ∧
      gen Y = L.normalCore.map (gen S).subtype := by
  obtain ⟨F,_,q,H,sur,e,size,m,h⟩ := LinearLength.primitive_quotient max
  letI : Finite F := Finite.of_surjective q sur
  have k : q.ker = L.normalCore := by
    apply le_antisymm
    · apply normal_le_normalCore.mpr
      rw [e]
      intro x hx
      exact show q x ∈ H from (MonoidHom.mem_ker.mp hx).symm ▸ H.one_mem
    apply (Subgroup.map_eq_bot_iff _).mp
    haveI : (L.normalCore.map q).Normal :=
      (show L.normalCore.Normal from inferInstance).map q sur
    apply eq_bot_iff.mpr
    rw [← h]
    apply normal_le_normalCore.mpr
    exact map_le_iff_le_comap.mpr (L.normalCore_le.trans e.le)
  have c := cover_of_image s (r := L.index^primCost b) sur (by
    intro _ Y a top
    rw [size]
    exact primitiveDiameterBound F b big ((small.sub (gen S)).image sur) H m h Y
      a.unit a.inv top)
  rw [k] at c
  exact c.schreier s (Subgroup.map_subtype_le _)

def byConj (n : U ≤ (Subgroup.normalizer A)) : U →* MulAut A :=
  A.normalizerMonoidHom.comp (inclusion n)

omit [DecidableEq G] in
theorem byConj_kernel (n : U ≤ (Subgroup.normalizer A)) :
    (byConj n).ker.map U.subtype ≤ centralizer A := by
  rintro _ ⟨x,h,rfl⟩
  have m : inclusion n x ∈ A.normalizerMonoidHom.ker := h
  rw [normalizerMonoidHom_ker] at m
  exact m

theorem base_meets [Finite G] (s : Alphabet S) (small : SmallSections G b)
    (a : Atom (gen S) A) (non : ⁅A,A⁆ ≠ ⊥) [IsSimpleGroup A] :
    Meets S (b^b) A := by
  let f := byConj a.norm
  have le : Nat.card f.range ≤ b^b := by
    have size := small.size A
    exact (Subgroup.card_le_card_group _).trans ((autos_card A).trans
      ((Nat.pow_le_pow_right Nat.card_pos size).trans (Nat.pow_le_pow_left size _)))
  have cover := cover_of_image s (r := b^b) f.rangeRestrict_surjective (by
    intro _ Y t top y
    exact Squared.small_ball t ((count _).trans le) y (by rw [top]; trivial))
  have miss : ¬A ≤ centralizer A := fun h => non (commutator_eq_bot_iff_le_centralizer.mpr h)
  obtain ⟨y,hy,n⟩ := Set.not_subset.mp miss
  rw [MonoidHom.ker_rangeRestrict] at cover
  obtain ⟨x,hx,mem⟩ := cover y (a.le hy)
  have c := byConj_kernel a.norm mem
  refine ⟨x,hx,?_,?_⟩
  · have t := (innerSet A).mul_mem (inner_act hy) ((innerSet A).inv_mem (inner_fixes c))
    simpa [mul_assoc] using t
  intro h
  exact n (by simpa using (centralizer (A : Set G)).mul_mem h c)

end BGT.Diameter
