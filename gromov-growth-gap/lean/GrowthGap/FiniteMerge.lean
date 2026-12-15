module
public import GrowthGap.FiniteLocated

/-! A balanced combination of short normal closures, inspired by
Eberhard, Maini, Sabatini and Tracey, Lemma 5.2. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Gap Classical
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] [DecidableEq G] {S : Finset G}
  {m r h k : ℕ} {L : Finset (Subgroup G)}

def Meets (S : Finset G) (r : ℕ) (A : Subgroup G) :=
  ∃ x ∈ S^r, x ∈ innerSet A ∧ x ∉ centralizer A

def Reaches (S : Finset G) (r : ℕ) (L : Finset (Subgroup G)) :=
  ∃ K : Subgroup G, Located S r K ∧ (∀ A ∈ L, K ≤ innerSet A) ∧ ∃ A ∈ L, A ≤ K

theorem merge (s : Alphabet S) (cap : Nat.card G < 2^m) (le : m ≤ r)
    (t : Packet (gen S) L) (ne : L.Nonempty)
    (bound : L.card ≤ 2^h) (meet : ∀ A ∈ L, Meets S r A) :
    Reaches S (3*r*8^h) L := by
  induction h generalizing L with
  | zero =>
    obtain ⟨A,hA⟩ := ne
    obtain ⟨x,hx,good,act⟩ := meet _ hA
    obtain ⟨K,p,sub,incl⟩ := locate s cap (t _ hA).1 hx good act
    rw [pow_zero,mul_one]
    rw [pow_zero] at bound
    exact ⟨_,p.pad s (by omega),fun B hB => (card_le_one.mp bound A hA B hB) ▸ sub,_,hA,incl⟩
  | succ h ih =>
    obtain ⟨I,inside,e⟩ := exists_subset_card_eq (min_le_left L.card (2^h))
    have step := ih (t.less inside)
      (card_pos.mp (e.trans_gt (lt_min (card_pos.mpr ne) (by positivity))))
      (e.le.trans (min_le_right _ _)) (fun A a => meet A (inside a))
    obtain ⟨K,p,ok,B,hB,incl⟩ := step
    let J := L.filter (fun A => ¬K ≤ innerSet A)
    have sub : J ⊆ L \ I := by
      intro A a
      obtain ⟨m,n⟩ := mem_filter.mp a
      exact mem_sdiff.mpr ⟨m,fun i => n (ok _ i)⟩
    have size : J.card ≤ 2^h := by
      apply le_trans (card_le_card sub)
      rw [card_sdiff_of_subset inside,e]
      rw [pow_succ] at bound
      omega
    rw [pow_succ,← mul_assoc]
    by_cases good : ∀ A ∈ L, K ≤ innerSet A
    · exact ⟨_,p.pad s (by omega),good,B,inside hB,incl⟩
    push Not at good
    obtain ⟨A,a,w⟩ := good
    have j : J ⊆ L := filter_subset _ _
    obtain ⟨M,q,all,C,hC,cl⟩ := ih (t.less j) ⟨_,mem_filter.mpr ⟨a,w⟩⟩ size
      (fun A b => meet A (j b))
    have low : m ≤ 3*r*8^h := le.trans ((by omega : r ≤ 3*r).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
    have piece := t C (j hC)
    refine ⟨_,p.bracket q s cap (by omega),?_,C,j hC,
      piece.1.survives piece.2 p.toPart (mem_filter.mp hC).2 cl⟩
    intro N n
    by_cases l : K ≤ innerSet N
    · rw [commutator_comm]
      exact (comm_closed (q.le.trans p.norm)).trans l
    exact (comm_closed (p.le.trans q.norm)).trans (all _ (mem_filter.mpr ⟨n,l⟩))

theorem merge_size (k2 : 2 ≤ k) (r : ℕ) :
    3*r*8^(Nat.log 2 k+1) ≤ r*k^8 := by
  have t := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have size : 2^(Nat.log 2 k+1) ≤ k^2 := by rw [pow_succ,sq]; exact Nat.mul_le_mul t k2
  have high := Nat.pow_le_pow_left size 3
  rw [← pow_mul,mul_comm _ 3,pow_mul] at high
  have e : 3 ≤ k^2 := by nlinarith
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right r e) high)
  exact le_of_eq (by ring)

theorem assemble (s : Alphabet S) (cap : Nat.card G < 2^m) (le : m ≤ r)
    (t : Packet (gen S) L) (ne : L.Nonempty) (two : 2 ≤ k)
    (bound : L.card ≤ k) (meet : ∀ A ∈ L, Meets S r A) : Reaches S (r*k^8) L := by
  have size := bound.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  obtain ⟨K,p,h,a⟩ := merge s cap le t ne size meet
  exact ⟨K,p.pad s (merge_size two _),h,a⟩

end BGT.Diameter
