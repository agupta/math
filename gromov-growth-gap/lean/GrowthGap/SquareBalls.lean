module
public import GrowthGap.SquareScale
public import GrowthGap.RelativeScales

/-! Working alphabets and the two uses of containment at a restart.
All comparisons of word balls remain in the original group. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T X : Finset G}
  {n D a b R V : ℕ}

set_option exponentiation.threshold 1000000000

theorem stable_ball (s : Alphabet S) (stable : S^(R+1) ⊆ S^R) :
    ∀ x ∈ gen S, x ∈ S^R := by
  intro x hx
  refine s.induction_left (p := fun y => y ∈ S^R) (one_mem_pow s.unit) ?_ hx
  intro y hy z hz
  apply stable
  rw [pow_succ']
  exact mul_mem_mul hy hz

theorem small_ball (s : Alphabet S) (cap : (S^R).card ≤ R) : ∀ x ∈ gen S, x ∈ S^R := by
  by_contra fail
  have growth (i) (hi : i ≤ R) : i+1 ≤ (S^i).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card
        ⟨pow_subset_pow_right s.unit (Nat.le_succ i),?_⟩))
      exact fun h => fail fun x hx => s.pad (stable_ball s h _ hx) (by omega)
  exact (Nat.not_succ_le_self _) ((growth R le_rfl).trans cap)

theorem safe_small (small : n < 10^40) : Safe n := by
  intro G g d S s cap _
  have bound : 2^(n^2) ≤ base n := by
    rw [sq,base,bits]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  exact small_ball s (cap.le.trans (bound.trans (Nat.le_self_pow (by decide) _)))

structure Small (S : Finset G) (n D : ℕ) : Prop where
  h : Scale n D
  s : Alphabet S
  cap : (S^(radius D)).card < 2^(n^2)

structure Ready (S : Finset G) (n D : ℕ) : Prop extends Small S n D where
  trim : S.card ≤ 2*n^2+1

namespace Small
variable (v : Small S n D)
include v

theorem below (le : a ≤ radius D) : (S^a).card < 2^(n^2) :=
  (card_at v.s le).trans_lt v.cap

theorem at_power (le : a ≤ 1000000000) : (S^(D^a)).card < 2^(n^2) :=
  v.below (v.h.radius_room le)

theorem relative (le : a ≤ radius D) {T : Finset G} (ne : T.Nonempty) :
    (S^a).card ≤ 2^(n^2)*T.card :=
  (v.below le).le.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ne))

theorem kernel_cap (le : b ≤ D^4) :
    (S^((2*n^2+b)*n^2+b)).card < 2^(n^2) := by
  have z : 2*n^2+b ≤ D^5 := by
    have := v.h.sq_le
    have := v.h.pow (by decide : 0 < 4)
    apply le_trans (b := D^4*3) (by omega)
    rw [pow_succ D 4]
    exact Nat.mul_le_mul_left _ (by have := v.h.dlarge; omega)
  apply v.below
  calc
    _ ≤ D^5*D + D^4 := Nat.add_le_add (Nat.mul_le_mul z v.h.sq_le) le
    _ ≤ D^6*2 := by
      rw [← pow_succ,show 5+1 = (6:ℕ) by decide]
      have := Nat.pow_le_pow_right v.h.dp (by decide : 4 ≤ 6)
      omega
    _ ≤ D^6*D := Nat.mul_le_mul_left _ v.h.dt
    _ ≤ _ := by rw [← pow_succ]; exact v.h.radius_room (by decide)

theorem normal (t : Alphabet T) (sub : T ⊆ S^(D^4)) :
    gen S ≤ (Subgroup.normalizer (gen (spin S T (n^2)))) :=
  short_normal v.s t sub (v.kernel_cap le_rfl)

theorem trimmed :
    ∃ T ⊆ S, gen T = gen S ∧ Ready T n D := by
  have cost : n^2 ≤ radius D := v.h.sq_le.trans (v.h.pow (by decide))
  obtain ⟨T,ts,t,eq,sz⟩ := small_generators v.s (v.below cost)
  exact ⟨T,ts,eq,⟨⟨v.h,t,(card_le_card (pow_subset_pow_left ts)).trans_lt v.cap⟩,sz⟩⟩

theorem enough : 2^(n^2) ≤ D^n := by
  rw [sq,pow_mul]
  exact Nat.pow_le_pow_left v.h.two_pow _

theorem cutoff : ∃ V, low D ≤ V ∧ V ≤ high D ∧ (S^(2*V)).card ≤ D*(S^V).card := by
  have last : (S^(high D)).card ≤ D^n * (S^0).card :=
    (v.at_power (by decide : 200001 ≤ 1000000000)).le.trans
      (v.enough.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,one_mem_pow v.s.unit⟩)))
  have room : low D*2^n ≤ high D :=
    (Nat.mul_le_mul_left _ v.h.two_pow).trans_eq (pow_succ D 200000).symm
  obtain ⟨t,lo,hi,db⟩ := ball_dilate v.s v.h.np (by decide : 0 < 2)
    (Nat.zero_le _) room last
  rw [mul_comm t] at db
  exact ⟨_,lo,by omega,db⟩

theorem contain (hi : V ≤ high D) (sub : T^(hide D) ⊆ S^(4*V))
    (le : 420000 ≤ a) : T^(D^a) ⊆ S^(D^a) := by
  have room : 4*V ≤ hide D := by
    apply (Nat.mul_le_mul (by have := v.h.dlarge; omega : 4 ≤ D) hi).trans
    rw [high,← pow_succ',hide]
    exact Nat.pow_le_pow_right v.h.dp (by decide)
  have short : T^(D^420000) ⊆ S^(D^420000) := sub.trans (pow_subset_pow_right v.s.unit room)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_mul,pow_mul]
  exact pow_subset_pow_left short

theorem reset (hi : V ≤ high D) (sub : T^(hide D) ⊆ S^(4*V))
    (t : Alphabet T) : Small T n D :=
  ⟨v.h,t,(card_le_card (v.contain hi sub (by decide : 420000 ≤ 1000000000))).trans_lt v.cap⟩

theorem reset_chain (hi : V ≤ high D) (sub : T^(hide D) ⊆ S^(4*V))
    (c : ShortChain (T^(width D)) (gen T)) : ShortChain (S^(width D)) (gen T) :=
  c.mono (v.contain hi sub (by decide))

end Small

namespace Ready
variable (v : Ready S n D)
include v

theorem trim_sq : S.card^2 ≤ D := by
  have b : S.card ≤ n^3 := by
    rw [pow_succ]
    have := v.h.np
    have p : 0 < n^2 := by positivity
    exact v.trim.trans ((show 2*n^2+1 ≤ n^2*3 by omega).trans
      (Nat.mul_le_mul_left _ (by have := v.h.large; omega)))
  exact (Nat.pow_le_pow_left b 2).trans (by rw [← pow_mul]; exact v.h.small (by decide))

theorem size : S.card ≤ D := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans v.trim_sq

theorem pairs : (S^2).card ≤ D := by
  rw [sq]
  exact card_mul_le.trans ((sq _).symm.le.trans v.trim_sq)

end Ready
end BGT.Gap.Squared
