module
public import GrowthGap.WideCell
public import GrowthGap.SquareRun
public import GrowthGap.RelativeImage

/-! Initial reduction for the relative logarithmic square.
The finite lower central term is needed only in the kernel.
In the quotient we pay an absolute bound on logarithmic volume,
and retain the much stronger relative bound for the walks. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Classical Finset Walks Subgroup
open scoped Pointwise

variable {G F : Type} [Group G] [DecidableEq G] [Group F] [DecidableEq F]
  {S T : Finset G} {n D t m : ℕ}

set_option exponentiation.threshold 3000000000

def wideRadius (D : ℕ) := D^3000000000

structure Wide (S : Finset G) (n D : ℕ) : Prop where
  h : Scale n D
  s : Alphabet S
  cap : (S^(wideRadius D)).card < 2^(n^2)*S.card

structure Bounded (S : Finset G) (n D : ℕ) : Prop where
  h : Scale n D
  s : Alphabet S
  cap : (S^(radius D)).card ≤ 2^(n^2)*S.card
  small : (S^(radius D)).card < 2^(seed n)
  pairs : (S^201).card ≤ 2^n*S.card

namespace Scale
variable (h : Scale n D)
include h

theorem wide_room {a : ℕ} (le : a ≤ 3000000000) : D^a ≤ wideRadius D :=
  Nat.pow_le_pow_right h.dp le

theorem early_cost : D*1000^n ≤ D^2 := by
  rw [sq]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left (by decide : 1000 ≤ 2^10) _).trans
  rw [← pow_mul,h.exp,base,bits]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))

theorem cell_cost : 2^(n^2)*2^((2^n)^240) < 2^(seed n) := by
  have b : n^2 ≤ 2^n := (Nat.pow_le_pow_right h.np (by decide)).trans h.dominates
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [← pow_mul]
  have z : 2^n ≤ 2^(n*240) := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by decide))
  apply (Nat.add_le_add_right (b.trans z) _).trans_lt
  rw [← two_mul,← pow_succ',seed]
  exact Nat.pow_lt_pow_right (by decide) (by have := h.np; omega)

theorem clean_room (cap : t ≤ D^2) :
    (2*seed n+2*t)*seed n+2*t ≤ wideRadius D := by
  have le := h.seed_le
  have up : seed n ≤ D^2 := le.trans (h.pow (by decide))
  apply (Nat.add_le_add (Nat.mul_le_mul (show 2*seed n+2*t ≤ 4*D^2 by omega) le)
    (show 2*t ≤ 2*D^2 by omega)).trans
  rw [mul_assoc,← pow_succ]
  apply le_trans (b := D^3*D)
  · have := Nat.pow_le_pow_right h.dp (by decide : 2 ≤ 3)
    exact (by omega : 4*D^3+2*D^2 ≤ D^3*6).trans
      (Nat.mul_le_mul_left _ (by have := h.dlarge; omega))
  rw [← pow_succ]
  exact h.wide_room (by decide)

theorem image_room (cap : t ≤ D^2) : t*radius D + 4*t ≤ wideRadius D := by
  rw [mul_comm t (radius D),← add_mul]
  have b : 4 ≤ radius D := by
    have := h.dlarge
    have := h.pow (by decide : 0 < 1000000000)
    unfold radius; omega
  apply (Nat.mul_le_mul (show radius D + 4 ≤ radius D*2 by omega) cap).trans
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.dt)).trans
  rw [radius,← pow_succ,← pow_add]
  exact h.wide_room (by decide)

end Scale

structure WideBase (S : Finset G) (n D t : ℕ) : Prop where
  lo : D ≤ t
  hi : t ≤ D^2
  ratio : (S^(1000*t)).card ≤ 2^n*(S^t).card

namespace Wide
variable (v : Wide S n D)
include v

theorem below (le : m ≤ wideRadius D) (p : 0 < t) :
    (S^m).card ≤ 2^(n^2)*(S^t).card :=
  (card_at v.s le).trans (v.cap.le.trans (Nat.mul_le_mul_left _ (by simpa using card_at v.s (show 1 ≤ t from p))))

theorem start : ∃ t, WideBase S n D t := by
  have h := v.h
  have last := v.below (h.wide_room (by decide : 2 ≤ 3000000000)) h.dp
  rw [sq n,pow_mul] at last
  obtain ⟨t,t1,t2,t3⟩ := ball_dilate v.s h.np (by decide) le_rfl h.early_cost last
  exact ⟨t,t1,(Nat.le_mul_of_pos_right _ (by decide : 0 < 1000)).trans t2,by rwa [mul_comm 1000]⟩

theorem cleanup (top : gen S = ⊤) (w : WideBase S n D t) :
    ∃ T ⊆ S^(4*t), (gen T).Normal ∧ FiniteDown (gen T) ∧
      (S^t).card ≤ 2^((2^n)^240)*T.card ∧ Alphabet T := by
  have h := v.h
  obtain ⟨Y,ys,b,dense,down⟩ := wide_cell v.s (Nat.le_self_pow h.np.ne' _)
    ((card_at v.s (by omega : 200*t ≤ 1000*t)).trans w.ratio)
  have size := (v.below (h.clean_room w.hi) (h.dp.trans_le w.lo)).trans
    (Nat.mul_le_mul_left _ dense)
  rw [← mul_assoc] at size
  have better := size.trans_lt (Nat.mul_lt_mul_of_pos_right h.cell_cost
    (card_pos.mpr ⟨_,b.unit⟩))
  obtain ⟨i,hi,normal⟩ := normal_stage v.s top ys better
  have it := hi.le.trans (h.seed_le.trans w.lo)
  exact ⟨spin S Y i,(spin_sub v.s ys i).trans (pow_subset_pow_right v.s.unit (by omega)),
    normal,down i it,dense.trans (Nat.mul_le_mul_left _ (card_le_card (spin_base v.s))),
    spin_alpha v.s b _⟩

theorem bounded (w : WideBase S n D t) (q : G →* F)
    (sub : T ⊆ S^(4*t)) (ker : gen T ≤ q.ker)
    (dense : (S^t).card ≤ 2^((2^n)^240)*T.card) (a : Alphabet T) :
    Bounded ((S^t).image q) n D := by
  have room := v.h.image_room w.hi
  have vol := v.below le_rfl (v.h.dp.trans_le w.lo)
  have b := vol.trans (Nat.mul_le_mul_left _ dense)
  rw [← mul_assoc] at b
  exact ⟨v.h,alpha_image q (v.s.power t),image_growth q v.s (by omega) vol,
    (image_bound q v.s room sub ker b (card_pos.mpr ⟨_,a.unit⟩)).trans_lt v.h.cell_cost,
    image_growth q v.s (by omega) w.ratio⟩

end Wide
end BGT.Gap.Squared
