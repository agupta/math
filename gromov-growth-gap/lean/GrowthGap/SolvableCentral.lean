module
public import GrowthGap.SolvablePairing

/-! A maximal abelian subgroup of a class-two group is normal. If the
center acts by distinct scalars then each nonzero weight has precisely
that subgroup for its inertia group. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open scoped commutatorElement
open Subgroup Module Classical

variable {F K V : Type} [Group F] [Field K] [AddCommGroup V] [Module K V]
  {A : Subgroup F} {τ : Representation K F V}

theorem maximal_abelian (F : Type) [Group F] [Finite F] :
    ∃ A : Subgroup F, IsMulCommutative A ∧ centralizer (A : Set F) ≤ A := by
  let P := fun k : ℕ => ∃ A : Subgroup F, IsMulCommutative A ∧ Nat.card A = k
  have b : P 1 := ⟨⊥,le_centralizer_iff_isMulCommutative.mp bot_le,by simp⟩
  obtain ⟨A,ab,sz⟩ := Nat.findGreatest_spec (show 1 ≤ Nat.card F from Nat.card_pos) b
  refine ⟨A,ab,?_⟩
  intro x hx
  let X : Set F := insert x A
  have comm : ∀ u ∈ X, ∀ v ∈ X, u*v = v*u := by
    intro u hu v hv
    rcases hu with rfl|u <;> rcases hv with rfl|v
    · rfl
    · exact (mem_centralizer_iff.mp hx _ v).symm
    · exact mem_centralizer_iff.mp hx _ u
    exact commute_in u v
  let T := Subgroup.closure X
  have tc : IsMulCommutative T := Subgroup.isMulCommutative_closure (fun u hu v hv _ => comm u hu v hv)
  have l : A ≤ T := fun _ h => subset_closure (Set.mem_insert_of_mem _ h)
  have size := Nat.le_findGreatest (P := P)
    (Nat.card_le_card_of_injective T.subtype T.subtype_injective) ⟨T,tc,rfl⟩
  have e : A = T := by
    by_contra ne
    have d := double_of_lt (l.lt_of_ne ne)
    have z : 0 < Nat.card A := Nat.card_pos
    omega
  rw [e]
  exact subset_closure (Set.mem_insert _ _)

structure CenterActs (τ : Representation K F V) where
  z : center F →* K
  inj : Function.Injective z
  scalar : ∀ g : center F, ∀ x, τ g.val x = z g • x

theorem CenterActs.detect (u : CenterActs τ) {g : F} (hg : g ∈ center F)
    {x : V} (nz : x ≠ 0) (fix : τ g x = x) : g = 1 := by
  let a := (⟨g,hg⟩ : center F)
  have d : u.z a = u.z 1 := by
    apply smul_left_injective K nz
    change u.z a • x = u.z 1 • x
    rw [← u.scalar,map_one,one_smul]
    exact fix
  exact congrArg (fun y : center F => y.val) (u.inj d)

theorem CenterActs.inertia_le [A.Normal] (u : CenterActs τ)
    (h : ClassTwo F) (max : centralizer (A : Set F) ≤ A)
    {χ : A → K} (ne : weight (τ.comp A.subtype) χ ≠ ⊥) : inertia A χ ≤ A := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  intro g hg
  apply max
  intro a ha
  have e : τ (g*a*g⁻¹) x = τ a x := by
    let y : A := ⟨a,ha⟩
    change (τ.comp A.subtype) (conjugation A g y) x = (τ.comp A.subtype) y x
    rw [weight_mem.mp hx,weight_mem.mp hx,hg y]
  have z : ⁅g,a⁆ = 1 := by
    apply u.detect (h _ _) nz
    rw [show ⁅g,a⁆ = a⁻¹ * (g*a*g⁻¹) from ?_,map_mul,mul_apply_eq_comp,e,τ.inv_self_apply]
    have m := mem_center_iff.mp (h g a) a
    calc
      _ = a⁻¹ * (a * ⁅g,a⁆) := (inv_mul_cancel_left _ _).symm
      _ = _ := by rw [m,commutatorElement_def]; group
  exact (commutatorElement_eq_one_iff_mul_comm.mp z).symm

end BGT.LinearLength
