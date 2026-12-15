module
public import GrowthGap.SignalTest

/-! Locating a low-cost block by summing information gains at all
integer block counts inside each dyadic interval. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Real
open scoped Pointwise

set_option exponentiation.threshold 300000
variable {u D j k i b m : ℕ}

theorem entropy_block (E : ℕ → ℝ) (bp : 0 < b) (mp : 0 < m)
    {c : ℝ} (cp : 0 ≤ c) (bound : E (b*2^m) ≤ E b + (m:ℝ)*c) :
    ∃ j, b ≤ j ∧ j < b*2^m ∧ (j:ℝ)*(E (j+1) - E j) ≤ 2*c := by
  by_contra! h
  have dbl {a : ℕ} (lo : b ≤ a) (hi : a*2 ≤ b*2^m) : E a+c < E (a*2) := by
    have ap : 0 < a := bp.trans_le lo
    have d (r : ℕ) (hr : r < a) : c/(a:ℝ) < E (a+r+1)-E (a+r) := by
      have t := h (a+r) (by omega) (by omega)
      have p := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity : 0 ≤ 2*c) t)
        (Nat.cast_nonneg _)
      rw [div_lt_iff₀ (by positivity),mul_comm]
      rw [Nat.cast_add] at t
      linarith only [t,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr.le : (r:ℝ) ≤ a) p.le]
    have s := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ap.ne')
      (fun r hr => d r (mem_range.mp hr))
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (a:ℝ) ≠ 0)] at s
    have e : ∑ r ∈ range a, (E (a+r+1) - E (a+r)) = E (a+a)-E a := by
      simpa only [add_zero,← add_assoc] using sum_range_sub (fun r => E (a+r)) a
    rw [e] at s
    rw [Nat.mul_two]
    linarith only [s]
  have e (i : ℕ) (hi : i < m) : E b + (i+1:ℝ)*c < E (b*2^(i+1)) := by
    induction i with
    | zero =>
      simpa using dbl (a := b) le_rfl (Nat.mul_le_mul_left _
        (Nat.le_self_pow mp.ne' 2))
    | succ i ih =>
      have lo : b ≤ b*2^(i+1) := Nat.le_mul_of_pos_right _ (by positivity)
      have t := dbl lo (by rw [mul_assoc,← pow_succ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi))
      rw [pow_succ _ (i+1),← mul_assoc]
      push_cast
      linarith only [t,ih (by omega)]
  have t := e (m-1) (by omega)
  rw [Nat.sub_add_cancel mp,Nat.cast_sub mp,Nat.cast_one,sub_add_cancel] at t
  exact t.not_ge bound

namespace Frame
variable (h : Frame u D)
include h

theorem block_limit (hi : i ≤ lastIndex u) (hj : j < D^501) :
    2*(blockSize D i+j*blockSize D i) ≤ walkRadius u D := by
  have t : 2*(j+1) ≤ D^1000 := by
    calc
      _ ≤ D*D^501 := Nat.mul_le_mul h.dt hj
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right h.dp (by decide)
  exact (by nlinarith only [Nat.mul_le_mul_right (blockSize D i) t] :
    2*(blockSize D i+j*blockSize D i) ≤ blockSize D i*D^1000).trans (h.block_room hi)

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {P : Law G}

theorem noise_upper (v : Ready S u D) (sub : (ambient v.alpha).dom ⊆ P.dom)
    (bound : P.dom ⊆ S^(D^2)) (hn : j ≤ walkRadius u D) :
    (P.noise (ambient v.alpha) j).entropy ≤ Real.log (S.card:ℝ) + bits u*(u:ℝ)^12 := by
  have room : D^2*(j+1) ≤ reach u D := by
    rw [Nat.mul_succ]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hn)
      (Nat.le_mul_of_pos_right _ h.walkRadius_pos)).trans h.window_reach
  have e := (card_le_card ((Law.noise_dom sub j).trans
    (flatten_le v.alpha.unit bound room))).trans v.relative
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,v.alpha.unit⟩)
  have dp := h.rdp
  apply Law.entropy_le
  apply (Nat.cast_le (α := ℝ) |>.mpr e).trans
  rw [Nat.cast_mul,Nat.cast_pow,Real.exp_add,Real.exp_log p,mul_comm]
  apply mul_le_mul_of_nonneg_left _ p.le
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,h.exp,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_comm ((bits u:ℕ):ℝ) ((u:ℝ)^12)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_of_le_one_right (by positivity) t

theorem noise_level (v : Ready S u D) (sub : (ambient v.alpha).dom ⊆ P.dom)
    (bound : P.dom ⊆ S^(D^2)) (hi : i ≤ lastIndex u) :
    let k := blockSize D i
    let Q := ambient v.alpha
    ∃ j, D^500 ≤ j ∧ j < D^501 ∧
      (j:ℝ)*((P.noise Q (k+j*k)).entropy - (P.noise Q (j*k)).entropy) ≤ 2*(u:ℝ)^12 := by
  intro k Q
  let E := fun a => (P.noise Q (a*k)).entropy
  have top : D^500*2^bits u = D^501 := by rw [← h.exp,← pow_succ]
  have room : D^501*k ≤ walkRadius u D :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.dp (by decide : 501 ≤ 1000))).trans
      ((Nat.mul_comm _ _).le.trans (h.block_room hi))
  have b : Real.log (S.card:ℝ) ≤ E (D^500) := by
    have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,v.alpha.unit⟩)
    have t : S.card ≤ (S^2).card := card_le_card fun _ h => in_power v.alpha.unit h (by decide)
    exact (Real.log_le_log p (Nat.cast_le.mpr t)).trans
      (P.noise_entropy ⟨_,(v.alpha.power 2).unit⟩ _)
  have lim : E (D^500*2^bits u) ≤ E (D^500) + (bits u:ℝ)*(u:ℝ)^12 := by
    rw [top]
    exact (h.noise_upper v sub bound room).trans (add_le_add b le_rfl)
  obtain ⟨j,lo,hj,c⟩ := entropy_block E (pow_pos h.dp _) h.bits_pos (by positivity) lim
  rw [top] at hj
  unfold E at c
  rw [Nat.succ_mul,add_comm (j*k)] at c
  exact ⟨_,lo,hj,c⟩

end Frame
end BGT.Gap
