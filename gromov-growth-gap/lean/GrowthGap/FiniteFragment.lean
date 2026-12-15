module
public import GrowthGap.FiniteAutos

/-! A minimal normal subgroup of a minimal normal subgroup is simple.
A proper core-free stabilizer misses all of its conjugates in a primitive action. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Finset Subgroup Gap Classical

variable {G : Type} [Group G] {U A B N K H : Subgroup G}

theorem central_norm : centralizer (A : Set G) ≤ (Subgroup.normalizer A) := by
  apply stable_of_turn
  intro g h
  apply turn_le.mpr
  intro x hx
  rwa [← mem_centralizer_iff.mp h _ hx,mul_inv_cancel_right]

variable [Finite G]

theorem Atom.fragment (a : Atom U N) (t : Atom N A) : IsSimpleGroup A := by
  apply Atom.simple
  refine ⟨⟨le_rfl,le_normalizer⟩,t.ne,?_⟩
  intro B sub norm
  apply t.small _ sub
  rw [← a.cover t.le t.ne]
  apply total_le.mpr
  intro C hc
  by_cases e : C = A
  · exact e.le.trans norm
  have c := family_atom a.norm t hc
  exact ((c.commute t e).trans (centralizer_le (show (B : Set G) ⊆ A from sub))).trans central_norm

omit [Finite G] in
theorem Atom.transitive (a : Atom ⊤ N) (max : IsCoatom H) (core : H.normalCore = ⊥) :
    N ⊔ H = ⊤ := by
  haveI : N.Normal := normalizer_eq_top_iff.mp (top_unique a.norm)
  apply max.2
  refine lt_of_le_of_ne le_sup_right ?_
  intro e
  have sub : N ≤ H := (le_sup_left : N ≤ N ⊔ H).trans_eq e.symm
  exact a.ne (eq_bot_iff.mpr ((normal_le_normalCore.mpr sub).trans core.le))

theorem Atom.missing (a : Atom ⊤ N) (max : IsCoatom H) (core : H.normalCore = ⊥)
    (t : Atom N A) : ¬A ≤ H := by
  haveI : N.Normal := normalizer_eq_top_iff.mp (top_unique a.norm)
  intro sub
  have le : total (family ⊤ A) ≤ H := by
    apply total_le.mpr
    intro B h
    obtain ⟨x,_,rfl⟩ := mem_family.mp h
    obtain ⟨z,hz,n,hn,rfl⟩ := mem_sup_of_normal_right.mp
      (show x ∈ H ⊔ N by rw [sup_comm,a.transitive max core]; trivial)
    rw [turn_mul,turn_eq.mpr (t.norm hn)]
    exact (turn_mono sub).trans (turn_eq.mpr (H.le_normalizer hz)).le
  rw [a.cover t.le t.ne] at le
  exact max.1 ((sup_eq_right.mpr le).symm.trans (a.transitive max core))

theorem Atom.size_primitive (a : Atom ⊤ N) (max : IsCoatom H) (core : H.normalCore = ⊥)
    {b : ℕ} (big : 2 ≤ b) (small : SmallSections G b) :
    Nat.card N ≤ 2^(2*b*(Nat.log 2 H.index+1)) := by
  haveI : N.Normal := normalizer_eq_top_iff.mp (top_unique a.norm)
  let l := Nat.log 2 H.index+1
  have power : H.index ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  by_cases comm : ⁅N,N⁆ = ⊥
  · letI : IsMulCommutative N := le_centralizer_iff_isMulCommutative.mp
      (commutator_eq_bot_iff_le_centralizer.mp comm)
    exact (LinearLength.regular_size (a.transitive max core) core).trans (power.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))))
  obtain ⟨A,t,_⟩ := get_atom (U := N) (N := N) ⟨le_rfl,N.le_normalizer⟩ a.ne
  letI := a.fragment t
  have bound := a.parts comm a.norm t t.le
  have card := bound.opposite (H := H) fun B h =>
    a.missing max core (family_atom a.norm t h)
  have size := card.trans (Nat.pow_le_pow_left power 2)
  rw [← pow_mul] at size
  have count := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp size
  have high : Nat.card A ≤ 2^b := (small.size A).trans (Nat.lt_two_pow_self).le
  rw [a.product comm a.norm t t.le]
  apply le_trans (Nat.pow_le_pow_left high _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left b count).trans
  change b*(l*2) ≤ 2*b*l
  exact le_of_eq (by ring)

end BGT.Diameter
