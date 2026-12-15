module
public import GrowthGap.StageSpeeds

/-! Digit and suffix estimates for packing. The last letter ranges
over the entire ambient generating set and contributes its full size. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} {x y : G}

def digitRadius (u : Plan) (D : ℕ) := (u.peak D)^4
def codeRadius (u : Plan) (D n : ℕ) := digitRadius u D*n+1

namespace Sized
variable (h : Sized u D)
include h

theorem digits_inside : digitRadius u D ≤ u.window D :=
  Nat.pow_le_pow_right h.max_pos (by decide)

theorem code_inside (le : n ≤ u.count) : codeRadius u D n ≤ u.window D := by
  have p := h.max_pos
  have t := Nat.one_le_pow 5 _ p
  have b := h.dt.trans h.max_le
  have e : digitRadius u D*n ≤ (u.peak D)^5 :=
    (Nat.mul_le_mul_left _ (le.trans (h.count_le.trans h.max_le))).trans_eq (pow_succ _ 4).symm
  have a : 2*(u.peak D)^5 ≤ u.window D := (Nat.mul_le_mul_right _ b).trans
    ((pow_succ' _ 5).symm.le.trans (Nat.pow_le_pow_right p (by decide)))
  unfold codeRadius
  omega

theorem stage_count (J : Finset (Fin (u.count))) : J.card ≤ D :=
  J.card_le_univ.trans (by rw [Fintype.card_fin]; exact h.count_le)

end Sized

namespace MixedDetector
variable (M : MixedDetector S u D)

theorem here (hx : x ∈ S^n) (hn : n ≤ u.window D) : x ∈ M.P.dom^(u.window D) :=
  M.O.pad (pow_subset_pow_left M.base hx) hn

structure Limited (x : G) : Prop where
  size : M.O.q x ≤ (D:ℝ)^400*M.a
  flux : M.Z.flux x ≤ tiny D 4000

structure Suffix (n : ℕ) (x : G) : Prop where
  size : M.O.q x ≤ (n+1:ℝ)*((D:ℝ)^400*M.a)
  dist : M.Z.d x ≤ ((D:ℝ)+2*n)*M.a

theorem letter_suffix (hx : x ∈ S) : M.Suffix 0 x := by
  have a : M.O.q x ≤ D*M.a := M.O.short x (M.base hx)
  constructor
  · rw [Nat.cast_zero,zero_add,one_mul]
    exact a.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ M.h.rd1 (by decide)) M.ap.le)
  rw [Nat.cast_zero,mul_zero,add_zero]
  exact (M.Z.projected _).trans a

theorem suffix_size (s : M.Suffix n y) (le : n ≤ D) : M.O.q y ≤ (D:ℝ)^405*M.a := by
  have a : (n:ℝ) ≤ D := by exact_mod_cast le
  have l := M.h.rlarge
  have e : (n:ℝ)+1 ≤ (D:ℝ)^2 := by nlinarith
  apply s.size.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ M.ap.le
  exact (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ (D:ℝ)^400)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ M.h.rd1 (by decide))

theorem suffix_dist (s : M.Suffix n y) (le : n ≤ D) : M.Z.d y ≤ (D:ℝ)^5*M.a := by
  have a : (n:ℝ) ≤ D := by exact_mod_cast le
  have l := M.h.rlarge
  have e : (D:ℝ)+2*n ≤ (D:ℝ)^2 := by nlinarith
  exact s.dist.trans (mul_le_mul_of_nonneg_right (e.trans
    (pow_le_pow_right₀ M.h.rd1 (by decide))) M.ap.le)

theorem prepend_error (l : M.Limited x) (s : M.Suffix n y) (le : n ≤ D) :
    M.Z.flux x * M.O.q y ≤ M.a := by
  apply (mul_le_mul l.flux (M.suffix_size s le) (M.O.motion.nn _) (M.h.tiny_pos _).le).trans
  rw [← mul_assoc,mul_comm (tiny D 4000)]
  have e := M.h.tiny_pay (by decide : 405+0 ≤ 4000)
  rw [show tiny D 0 = 1 by simp [tiny]] at e
  exact mul_le_of_le_one_left M.ap.le e

theorem prepend_suffix (hx : x ∈ S^(digitRadius u D)) (hy : y ∈ S^(codeRadius u D n))
    (l : M.Limited x) (d : M.Z.d x ≤ M.a) (s : M.Suffix n y) (le : n ≤ u.count) :
    M.Suffix (n+1) (x*y) := by
  have a := M.here hx M.h.digits_inside
  have b := M.here hy (M.h.code_inside le)
  constructor
  · apply (M.O.motion.subadd a b).trans
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact add_le_add s.size l.size
  rw [Nat.cast_succ]
  linarith only [M.Z.product a b,d,s.dist,M.prepend_error l s (le.trans M.h.count_le)]

theorem decode_error (hx : x ∈ S^(digitRadius u D)) (hy : y ∈ S^(codeRadius u D n))
    (l : M.Limited x) (s : M.Suffix n y) (le : n ≤ u.count) :
    |M.Z.d (x*y)-M.Z.d x| ≤ (D:ℝ)^6*M.a := by
  have e := le.trans M.h.count_le
  apply (M.Z.radius_step (M.here hx M.h.digits_inside) (M.here hy (M.h.code_inside le))).trans
  apply (add_le_add (M.suffix_dist s e) (M.prepend_error l s e)).trans
  have b := mul_le_mul_of_nonneg_right (one_le_pow₀ M.h.rd1 (n := 5)) M.ap.le
  have c := mul_le_mul_of_nonneg_right (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))
    (mul_nonneg (by positivity : 0 ≤ (D:ℝ)^5) M.ap.le)
  rw [pow_succ' (D:ℝ) 5]
  linarith only [b,c]

include M in
theorem decode_gap : 2*((D:ℝ)^6*M.a) < (D:ℝ)^109*M.a := by
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ M.ap
  exact (mul_lt_mul_of_pos_right (by linarith only [M.h.rlarge] : 2 < (D:ℝ))
    (pow_pos M.h.rdp _)).trans_le
      ((pow_succ' _ 6).symm.le.trans (pow_le_pow_right₀ M.h.rd1 (by decide)))

end MixedDetector

/-- At each stage the outputs have pairwise separated radii. Earlier
observers have a joint bound on the same outputs. -/
def Digits {M : MixedDetector S u D} (L : Observers M) : Prop :=
  ∃ f : Fin D → G, (∀ i, f i ∈ S^(digitRadius u D)) ∧ (∀ i, M.Limited (f i)) ∧
    (∀ j ∈ L.I, ∀ i, (L.H j).Limited (f i) ∧ (L.H j).Z.d (f i) ≤ (L.H j).a) ∧
    ∀ i j, i ≠ j → (D:ℝ)^109*M.a ≤ |M.Z.d (f i)-M.Z.d (f j)|

end BGT.Gap
