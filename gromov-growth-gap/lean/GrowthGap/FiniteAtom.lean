module
public import GrowthGap.SimpleGap
public import GrowthGap.FiniteOrders

/-! Minimal normal subgroups of varying subgroups, kept in ambient coordinates. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Subgroup Gap Classical

variable {G : Type} [Group G] {U A B N J K : Subgroup G} {g h : G}

structure Part (U A : Subgroup G) : Prop where
  le : A ≤ U
  norm : U ≤ (Subgroup.normalizer A)

structure Atom (U A : Subgroup G) : Prop extends Part U A where
  ne : A ≠ ⊥
  small : ∀ B : Subgroup G, B ≤ A → U ≤ (Subgroup.normalizer B) → B = ⊥ ∨ B = A

def turn (g : G) (A : Subgroup G) := A.map (MulAut.conj g).toMonoidHom

theorem turn_le : turn g A ≤ B ↔ ∀ x ∈ A, g*x*g⁻¹ ∈ B := map_le_iff_le_comap

theorem turn_mono (le : A ≤ B) : turn g A ≤ turn g B := Subgroup.map_mono le

theorem turn_id (A : Subgroup G) : turn 1 A = A := by
  ext x
  simp [turn]

theorem turn_mul (g h : G) (A : Subgroup G) : turn (g*h) A = turn g (turn h A) := by
  unfold turn
  rw [map_map,map_mul]
  rfl

theorem turn_inv (g : G) (A : Subgroup G) : turn g⁻¹ (turn g A) = A := by
  rw [← turn_mul,inv_mul_cancel,turn_id]

theorem turn_bot (g : G) : turn g ⊥ = (⊥ : Subgroup G) := map_bot _

theorem turn_eq : turn g A = A ↔ g ∈ (Subgroup.normalizer A) := by
  constructor
  · intro e
    refine mem_normalizer_iff.mpr fun x => ⟨turn_le.mp e.le x,?_⟩
    intro hx
    have t : turn g⁻¹ A = A := by nth_rw 1 [← e]; exact turn_inv g A
    simpa [mul_assoc] using turn_le.mp t.le _ hx
  intro n
  apply le_antisymm (turn_le.mpr (fun _ hx => conjugate_mem n hx))
  intro x hx
  exact ⟨_,conjugate_mem ((Subgroup.normalizer (A : Set G)).inv_mem n) hx,
    show g*(g⁻¹*x*(g⁻¹)⁻¹)*g⁻¹ = x by group⟩

theorem turn_norm (g : G) (A : Subgroup G) :
    turn g (Subgroup.normalizer A) = (Subgroup.normalizer (turn g A)) :=
  map_equiv_normalizer_eq _ _

theorem turn_card (g : G) (A : Subgroup G) : Nat.card (turn g A) = Nat.card A :=
  Nat.card_congr (A.equivMapOfInjective _ (MulAut.conj g).injective).symm.toEquiv

theorem Atom.conjugate (a : Atom U A) (ng : g ∈ (Subgroup.normalizer U)) : Atom U (turn g A) := by
  have n : turn g U = U := turn_eq.mpr ng
  refine ⟨⟨(turn_mono a.le).trans n.le,?_⟩,?_,?_⟩
  · rw [← turn_norm]
    exact n.ge.trans (turn_mono a.norm)
  · intro t
    exact a.ne ((turn_inv g A).symm.trans ((congrArg (turn g⁻¹) t).trans (turn_bot _)))
  intro B le norm
  have nb : U ≤ (Subgroup.normalizer (turn g⁻¹ B)) := by
    rw [← turn_norm]
    exact (turn_eq.mpr ((Subgroup.normalizer (U : Set G)).inv_mem ng)).ge.trans (turn_mono norm)
  rcases a.small _ ((turn_mono le).trans_eq (turn_inv _ _)) nb with t|t
  · left
    simpa only [← turn_mul,mul_inv_cancel,turn_id,turn_bot] using congrArg (turn g) t
  right
  simpa only [← turn_mul,mul_inv_cancel,turn_id] using congrArg (turn g) t

theorem Atom.perfect (a : Atom U A) (n : ⁅A,A⁆ ≠ ⊥) : ⁅A,A⁆ = A :=
  (a.small _ (commutator_le_self A) (normalizes_bracket a.norm a.norm)).resolve_left n

theorem Atom.disjoint (a : Atom U A) (b : Atom U B) (ne : A ≠ B) : A ⊓ B = ⊥ := by
  have n := norm_inf a.norm b.norm
  rcases a.small _ inf_le_left n with t|t
  · exact t
  exact (b.small _ inf_le_right n).resolve_right (fun e => ne (t.symm.trans e))

theorem Atom.commute (a : Atom U A) (b : Atom U B) (ne : A ≠ B) :
    A ≤ centralizer B := by
  apply commutator_eq_bot_iff_le_centralizer.mp
  apply eq_bot_iff.mpr
  rw [← a.disjoint b ne]
  refine le_inf ?_ (comm_closed (a.le.trans b.norm))
  rw [commutator_comm]
  exact comm_closed (b.le.trans a.norm)

theorem Atom.simple (a : Atom A A) : IsSimpleGroup A :=
  Subgroup.isSimpleGroup_iff.mpr ⟨a.ne,fun B le n =>
    a.small B le ((normal_subgroupOf_iff_le_normalizer le).mp n)⟩

theorem self_atom (A : Subgroup G) [IsSimpleGroup A] : Atom A A := by
  obtain ⟨ne,h⟩ := Subgroup.isSimpleGroup_iff.mp (inferInstance : IsSimpleGroup A)
  exact ⟨⟨le_rfl,le_normalizer⟩,ne,fun B le n =>
    h B le ((normal_subgroupOf_iff_le_normalizer le).mpr n)⟩

theorem get_atom [Finite G] (p : Part U N) (ne : N ≠ ⊥) :
    ∃ A, Atom U A ∧ A ≤ N := by
  have ex : ∃ n : ℕ, ∃ A : Subgroup G,
      A ≤ N ∧ U ≤ (Subgroup.normalizer A) ∧ A ≠ ⊥ ∧ Nat.card A = n :=
    ⟨_,N,le_rfl,p.norm,ne,rfl⟩
  obtain ⟨A,le,n,t,eq⟩ := Nat.find_spec ex
  refine ⟨A,⟨⟨le.trans p.le,n⟩,t,?_⟩,le⟩
  intro B l u
  by_cases zero : B = ⊥
  · exact Or.inl zero
  have low := Nat.find_min' ex ⟨_,l.trans le,u,zero,rfl⟩
  right
  by_contra v
  have bound := LinearLength.double_of_lt (l.lt_of_ne v)
  have size : 0 < Nat.card B := Nat.card_pos
  omega

end BGT.Diameter
