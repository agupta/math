module
public import GrowthGap.FiniteFamily

/-! Logarithmic weights and products of minimal normal subgroups. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open scoped commutatorElement
open Finset Subgroup Gap Classical

variable {G : Type} [Group G] {U A B N J K V : Subgroup G} {L : Finset (Subgroup G)}

theorem card_join (n : B ≤ (Subgroup.normalizer A)) (zero : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B) := fun z => ⟨z.1.val*z.2.val,
    (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) z.1.property)
      ((le_sup_right : B ≤ A ⊔ B) z.2.property)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    have e : x.val*y.val = a.val*b.val := congrArg Subtype.val h
    have t : a.val⁻¹*x.val = b.val*y.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← e,mul_inv_cancel_right]
    have mem : a.val⁻¹*x.val ∈ A ⊓ B :=
      ⟨A.mul_mem (A.inv_mem a.property) x.property,t.symm ▸ B.mul_mem b.property (B.inv_mem y.property)⟩
    rw [zero,mem_bot,inv_mul_eq_one] at mem
    rw [mem] at e
    exact Prod.ext (Subtype.ext mem.symm) (Subtype.ext (mul_left_cancel e))
  have onto : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rw [sup_comm] at hx
    obtain ⟨a,h,b,k,rfl⟩ := sup_form le_rfl n hx
    exact ⟨(⟨a,h⟩,⟨b,k⟩),rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm.trans (Nat.card_prod A B)

def Packet (U : Subgroup G) (L : Finset (Subgroup G)) : Prop :=
  ∀ A ∈ L, Atom U A ∧ ⁅A,A⁆ ≠ ⊥

theorem Packet.less (t : Packet U L) {I : Finset (Subgroup G)} (sub : I ⊆ L) : Packet U I :=
  fun A a => t A (sub a)

theorem Packet.below (t : Packet U L) : total L ≤ U :=
  total_le.mpr fun A h => (t A h).1.le

theorem Packet.card (t : Packet U L) : Nat.card (total L) = ∏ A ∈ L, Nat.card A := by
  induction L using Finset.induction_on with
  | empty => simp [total]
  | @insert A L out ih =>
    obtain ⟨a,non⟩ := t A (mem_insert_self _ _)
    have rest := t.less (subset_insert A L)
    have c : total L ≤ centralizer A := by
      apply total_le.mpr
      intro B h
      exact (rest B h).1.commute a (fun e => out (e ▸ h))
    have z : A ⊓ total L = ⊥ :=
      eq_bot_iff.mpr ((inf_le_inf_left A c).trans (a.center non).le)
    rw [total_insert,card_join (rest.below.trans a.norm) z,ih rest,prod_insert out]

def weight (A : Subgroup G) := Nat.log 2 (Nat.card A)

variable [Finite G]

theorem Atom.size (a : Atom U A) : 2 ≤ Nat.card A := by
  have h := LinearLength.double_of_lt (bot_lt_iff_ne_bot.mpr a.ne)
  rwa [Subgroup.card_bot,mul_one] at h

theorem Atom.pos (a : Atom U A) : 1 ≤ weight A := Nat.le_log_of_pow_le (by decide)
  (by rw [pow_one]; exact a.size)

theorem Packet.bound (t : Packet U L) : L.card ≤ weight U := by
  apply Nat.le_log_of_pow_le (by decide)
  apply le_trans _ (Subgroup.card_le_of_le t.below)
  rw [t.card,← prod_const]
  exact prod_le_prod' fun A h => (t A h).1.size

theorem Atom.parts (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥)
    (n : U ≤ (Subgroup.normalizer V)) (b : Atom V A) (le : A ≤ N) : Packet V (family U A) := by
  intro B h
  have c := family_atom n b h
  exact ⟨c,a.piece non n c ((include_total h).trans_eq (a.cover le b.ne))⟩

theorem Atom.product (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥)
    (n : U ≤ (Subgroup.normalizer V)) (b : Atom V A) (le : A ≤ N) :
    Nat.card N = Nat.card A ^ (family U A).card := by
  have e := (a.parts non n b le).card
  rw [a.cover le b.ne] at e
  rw [e,← prod_const]
  exact prod_congr rfl fun _ h => family_card h

theorem Atom.weights (a : Atom U N) (non : ⁅N,N⁆ ≠ ⊥)
    (n : U ≤ (Subgroup.normalizer V)) (b : Atom V A) (le : A ≤ N) :
    weight A * (family U A).card ≤ weight N := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul,a.product non n b le]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ Nat.card_pos.ne') _

end BGT.Diameter
