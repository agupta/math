module
public import GrowthGap.WideScore
public import GrowthGap.WideReduction
public import GrowthGap.SquaredConjugation

/-! Working scale for the mixed path on a large alphabet.
The cutoff is taken in the union of the two alphabets, so a
large conjugator does not enter the initial energy bound. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Real
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S T : Finset G} {n D i V : ℕ}

set_option exponentiation.threshold 1000000000

def wideBlock (D i : ℕ) := (2^i*D^70000)^2
def wideLow (D : ℕ) := D^110000
def wideHigh (D : ℕ) := D^110001
def long (D : ℕ) := D^110015
def Holds (S T : Finset G) (D : ℕ) : Prop :=
  T^(hide D) ⊆ (T ∪ S^2)^(4*wideHigh D)

theorem wideReal (D i : ℕ) : (wideBlock D i:ℝ) = (speed i * (D:ℝ)^70000)^2 := by
  simp only [wideBlock,speed,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]

theorem wide_root (i : ℕ) : sqrt (wideBlock D i:ℝ) = speed i*(D:ℝ)^70000 := by
  have := speed_pos i
  rw [wideReal,sqrt_sq (by positivity)]

namespace Scale
variable (h : Scale n D)
include h

theorem wide_walk_room : long D * window D ≤ radius D := by
  rw [long,window,ceiling,← pow_mul,← pow_add]
  exact h.radius_room (by decide)

theorem wide_blend (s : Alphabet S) (inc : T ⊆ S^(long D)) (B : Choice T) (i : ℕ) :
    (B.law.blend (ambient s) i).dom ⊆ S^(long D) := by
  rw [blend_dom]
  exact union_subset inc (pow_subset_pow_right s.unit (h.dt.trans (h.pow (by decide))))

theorem wide_initial (lo : wideLow D ≤ V) :
    4*regularizer D*D*((D^2:ℕ):ℝ)^2 ≤ tolerance D*(V:ℝ)^2 := by
  have dp := h.rdp
  rw [regularizer,Nat.cast_pow,tolerance,le_inv_mul_iff₀ (pow_pos dp _)]
  have v : (D:ℝ)^110000 ≤ V := by exact_mod_cast lo
  calc
    _ ≤ (D:ℝ)^10 * (D * D^200000 * D * ((D:ℝ)^2)^2) := by gcongr; linarith only [h.rlarge]
    _ = (D:ℝ)^200016 := by ring
    _ ≤ ((D:ℝ)^110000)^2 := by rw [← pow_mul]; exact pow_le_pow_right₀ h.rd1 (by decide)
    _ ≤ _ := by gcongr

theorem wide_block_pos (i : ℕ) : 0 < wideBlock D i := by
  have := h.dp
  unfold wideBlock
  positivity

theorem wide_block_room (hi : i ≤ endIndex n) :
    wideBlock D i*D^1000 ≤ window D := by
  calc
    _ ≤ (ceiling D * ceiling D)^2*ceiling D :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul (h.speed_bound hi)
        (h.max_pow (by decide))) _) (h.max_pow (by decide))
    _ ≤ _ := by
      rw [← sq,← pow_mul,← pow_succ,window]
      exact Nat.pow_le_pow_right h.max_pos (by decide)

theorem wide_block_twice (hi : i ≤ endIndex n) : 2*wideBlock D i ≤ window D := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (h.dt.trans (h.pow (by decide)))).trans (h.wide_block_room hi)

theorem wide_mixed_room (hi : i ≤ endIndex n) :
    2*(wideBlock D i+D^500*2^bits n*wideBlock D i) ≤ window D := by
  rw [show 2^bits n = D from h.exp.symm,← pow_succ]
  have dp := h.dp
  have b : 1 ≤ D^(500+1) := pow_pos dp _
  have large := h.dlarge
  refine le_trans ?_ (h.wide_block_room hi)
  rw [← one_add_mul,← mul_assoc,mul_comm (wideBlock D i)]
  apply Nat.mul_le_mul_right
  apply le_trans (b := D^(500+1)*D)
  · exact (show 2*(1+D^(500+1)) ≤ D^(500+1)*4 by omega).trans
      (Nat.mul_le_mul_left _ (by omega))
  rw [← pow_succ]
  exact Nat.pow_le_pow_right h.dp (by decide)

theorem wide_drift (i : ℕ) :
    ((D^500*2^bits n:ℕ):ℝ)*sqrt (wideBlock D i:ℝ)*precision D i ≤ 1/10^15 := by
  have dp := h.rdp
  have sp := speed_pos i
  rw [show 2^bits n = D from h.exp.symm,← pow_succ,Nat.cast_pow,wide_root,precision]
  field_simp
  calc
    _ ≤ (D:ℝ)^501*D := by gcongr; linarith only [h.rbig]
    _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem wide_width (i : ℕ) : D*speed i ≤ sqrt (wideBlock D i:ℝ)/10^15 := by
  have sp := speed_pos i
  rw [wide_root]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := by gcongr; linarith only [h.rbig]
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem wide_error_active (i : ℕ) {z : ℝ} (b : ((2*wideBlock D i:ℕ):ℝ)*z ≤ 145) :
    z ≤ ((2*(rank n:ℝ)^3)⁻¹)^2 * activeError D i^2 := by
  have rp := Nat.cast_pos (α := ℝ) |>.mpr h.rp
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.wide_block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*wideBlock D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,wideReal,activeError]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) h.rank_cost
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

theorem wide_error_ambient (i : ℕ) {z : ℝ}
    (b : ((2*wideBlock D i:ℕ):ℝ)*z ≤ 96*D*speed i^2) :
    z ≤ ((2*(rank n:ℝ)^3)⁻¹)^2 * tiny D 65000^2 := by
  have rp := Nat.cast_pos (α := ℝ) |>.mpr h.rp
  have dp := h.rdp
  have sp := speed_pos i
  have p := h.wide_block_pos i
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (by omega : 0 < 2*wideBlock D i))
  refine b.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,wideReal,tiny]
  field_simp
  calc
    _ ≤ (D:ℝ)*D := mul_le_mul (by linarith only [h.rlarge]) h.rank_cost
      (by positivity) (by positivity)
    _ ≤ _ := by rw [← sq]; exact pow_le_pow_right₀ h.rd1 (by decide)

end Scale
end BGT.Gap.Squared
