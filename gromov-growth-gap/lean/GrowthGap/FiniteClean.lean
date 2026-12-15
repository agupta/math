module
public import GrowthGap.FiniteMeet

/-! Removing a maximal soluble normal subgroup, and separating
each element by its action on a minimal normal subgroup. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Subgroup Gap Classical

variable {G F : Type} [Group G] [Group F]

def Clean (G : Type) [Group G] : Prop :=
  ∀ A : Subgroup G, A.Normal → Group.IsSolvable A → A = ⊥

theorem solvable_preimage (q : G →* F) (sol : Group.IsSolvable q.ker) {N : Subgroup F}
    (h : Group.IsSolvable N) : Group.IsSolvable (N.comap q) := by
  have le : q.ker ≤ N.comap q := by
    intro x h
    change q x ∈ N
    rw [MonoidHom.mem_ker.mp h]
    exact N.one_mem
  apply solvable_of_ker_le_range (inclusion le) (q.subgroupComap N)
  intro x hx
  have e : q x.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  exact ⟨⟨_,MonoidHom.mem_ker.mpr e⟩,rfl⟩

theorem restrict_soluble {q : G →* F} (sol : Group.IsSolvable q.ker) (H : Subgroup G) :
    Group.IsSolvable (q.subgroupMap H).ker := by
  let K := (q.subgroupMap H).ker
  have le : K.map H.subtype ≤ q.ker := by
    rintro _ ⟨x,h,rfl⟩
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp h))
  let f : K →* q.ker := (H.subtype.comp K.subtype).codRestrict q.ker
    fun x => le ⟨_,x.property,rfl⟩
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.val) e))
  exact solvable_of_solvable_injective inj

variable [Finite G]

theorem clean_image (no : ¬Group.IsSolvable G) :
    ∃ (F : Type) (_ : Group F) (_ : Nontrivial F) (q : G →* F),
      Function.Surjective q ∧ Group.IsSolvable q.ker ∧ Clean F := by
  let L : Set (Subgroup G) := {K | K.Normal ∧ Group.IsSolvable K}
  obtain ⟨K,h⟩ := (Set.toFinite L).exists_maximal ⟨⊥,inferInstance,inferInstance⟩
  letI : K.Normal := h.prop.1
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective K
  have sol : Group.IsSolvable q.ker := ker.symm ▸ h.prop.2
  have ne : K ≠ ⊤ := by
    intro e
    have s : Group.IsSolvable (⊤ : Subgroup G) := e ▸ h.prop.2
    exact no (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
      (fun x => ⟨⟨x,mem_top _⟩,rfl⟩))
  refine ⟨_,_,QuotientGroup.nontrivial_iff.mpr ne,q,sur,sol,?_⟩
  intro N _ t
  have eq : (⊥ : Subgroup (G ⧸ K)).comap q = K := ker
  have le : K ≤ N.comap q := eq.ge.trans (comap_mono bot_le)
  have e := le_antisymm (h.le_of_ge
    (show N.comap q ∈ L from ⟨normal_comap q,solvable_preimage q sol t⟩) le) le
  exact comap_injective sur (e.trans eq.symm)

omit [Finite G] in
theorem Clean.non (h : Clean G) {A : Subgroup G} (a : Atom ⊤ A) :
    ⁅A,A⁆ ≠ ⊥ := by
  intro e
  apply a.ne
  apply h _ (normalizer_eq_top_iff.mp (top_unique a.norm))
  apply isSolvable_of_comm
  have c := commutator_eq_bot_iff_le_centralizer.mp e
  exact fun x y => Subtype.ext (mem_centralizer_iff.mp (c y.property) _ x.property)

theorem Clean.detect (h : Clean G) {x : G} (ne : x ≠ 1) :
    ∃ A : Subgroup G, Atom ⊤ A ∧ x ∉ centralizer A := by
  by_contra! fail
  let D := ⨅ (A : Subgroup G) (_ : Atom ⊤ A), centralizer (A : Set G)
  have sub : ⊤ ≤ (Subgroup.normalizer (D : Set G)) := by
    apply stable_of_turn
    intro g _
    unfold D
    apply le_iInf
    intro A
    apply le_iInf
    intro a
    have e := turn_eq.mpr (stable_centralizer a.norm (mem_top g))
    exact (turn_mono (iInf_le_of_le A (iInf_le _ a))).trans e.le
  have inside : x ∈ D := mem_iInf.mpr fun A => mem_iInf.mpr (fail A)
  obtain ⟨A,a,le⟩ := get_atom (U := ⊤) (N := D) ⟨le_top,sub⟩
    (fun e => ne (mem_bot.mp (e ▸ inside)))
  have central : A ≤ centralizer A := le.trans (iInf_le_of_le A (iInf_le _ a))
  exact h.non a (commutator_eq_bot_iff_le_centralizer.mpr central)

end BGT.Diameter
