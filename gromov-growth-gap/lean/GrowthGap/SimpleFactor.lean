module
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.Zorn

/-! Simple quotients of finitely generated perfect groups. -/

@[expose] public noncomputable section
namespace BGT.Factors
open scoped commutatorElement
open Subgroup Classical

variable {G T : Type} [Group G] [Group T]

theorem bound_generators {s : Set G} (f : s.Finite) {C : Set (Subgroup G)}
    (ne : C.Nonempty) (dir : DirectedOn (· ≤ ·) C)
    (le : ∀ x ∈ s, ∃ H ∈ C, x ∈ H) : ∃ K ∈ C, s ⊆ K := by
  induction s, f using Set.Finite.induction_on with
  | empty => exact ⟨_,ne.choose_spec,Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨H,hc,hx⟩ := le x (Set.mem_insert _ _)
    obtain ⟨K,kc,sub⟩ := ih (fun y hy => le _ (Set.mem_insert_of_mem _ hy))
    obtain ⟨L,lc,h,k⟩ := dir H hc K kc
    exact ⟨L,lc,Set.insert_subset (h hx) (sub.trans k)⟩

theorem maximal_normal (G : Type) [Group G] [Group.FG G] [Nontrivial G] :
    ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊤ ∧
      ∀ H : Subgroup G, H.Normal → K ≤ H → H = K ∨ H = ⊤ := by
  let S := {M : Subgroup G | M.Normal ∧ M ≠ ⊤}
  have bound : ∀ C ⊆ S, IsChain (· ≤ ·) C →
      ∀ Y ∈ C, ∃ L ∈ S, ∀ H ∈ C, H ≤ L := by
    intro C c chain Y hy
    let : Nonempty C := ⟨⟨Y,hy⟩⟩
    let L := ⨆ J : C, J.val
    have dir : Directed (· ≤ ·) (fun J : C => J.val) := by
      intro A B
      obtain ⟨H,hC,h,k⟩ := chain.directedOn _ A.property _ B.property
      exact ⟨⟨H,hC⟩,h,k⟩
    have mem {x : G} : x ∈ L ↔ ∃ H ∈ C, x ∈ H := by
      constructor
      · intro hx
        obtain ⟨J,m⟩ := (mem_iSup_of_directed dir).mp hx
        exact ⟨J.val,J.property,m⟩
      rintro ⟨J,hJ,hx⟩
      exact (mem_iSup_of_directed dir).mpr ⟨⟨J,hJ⟩,hx⟩
    have n : L.Normal := by
      constructor
      intro x hx g
      obtain ⟨J,j,a⟩ := mem.mp hx
      exact mem.mpr ⟨J,j,(c j).1.conj_mem _ a _⟩
    have neq : L ≠ ⊤ := by
      intro h
      obtain ⟨T,top,f⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
      obtain ⟨H,a,sub⟩ := bound_generators f ⟨_,hy⟩ chain.directedOn
        (fun x _ => mem.mp (h.symm ▸ mem_top x))
      exact (c a).2 (top_unique (top ▸ (closure_le H).mpr sub))
    exact ⟨L,⟨n,neq⟩,fun H h => le_iSup (fun J : C => J.val) (⟨H,h⟩ : C)⟩
  obtain ⟨K,_,max⟩ := zorn_le_nonempty₀ S bound ⊥ ⟨inferInstance,bot_ne_top⟩
  refine ⟨K,max.prop.1,max.prop.2,?_⟩
  intro H n le
  by_cases t : H = ⊤
  · exact Or.inr t
  exact Or.inl (le_antisymm (max.le_of_ge ⟨n,t⟩ le) le)

theorem simple_quotient (G : Type) [Group G] [Group.FG G] [Nontrivial G] :
    ∃ (T : Type) (_ : Group T) (_ : IsSimpleGroup T) (q : G →* T), Function.Surjective q := by
  obtain ⟨K,n,ne,max⟩ := maximal_normal G
  let : Nontrivial (G ⧸ K) := QuotientGroup.nontrivial_iff.mpr ne
  let q := QuotientGroup.mk' K
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective K
  refine ⟨G ⧸ K,inferInstance,⟨?_⟩,q,sur⟩
  intro H norm
  have ker : (⊥ : Subgroup (G ⧸ K)).comap q = K :=
    QuotientGroup.ker_mk' K
  have le : K ≤ H.comap q := ker.ge.trans (comap_mono bot_le)
  rcases max _ (normal_comap q) le with same|all
  · exact Or.inl (comap_injective sur (same.trans ker.symm))
  exact Or.inr (comap_injective sur (all.trans (comap_top q).symm))

theorem perfect_image {q : G →* T} (sur : Function.Surjective q)
    (perf : ⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ = ⊤) : ⁅(⊤ : Subgroup T),(⊤ : Subgroup T)⁆ = ⊤ := by
  have e := congrArg (Subgroup.map q) perf
  rwa [map_commutator,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur] at e

theorem perfect_subgroup {P : Subgroup G} (perf : ⁅P,P⁆ = P) :
    ⁅(⊤ : Subgroup P),(⊤ : Subgroup P)⁆ = ⊤ := by
  apply Subgroup.map_injective P.subtype_injective
  rw [map_commutator,← MonoidHom.range_eq_map,range_subtype,perf]

end BGT.Factors
