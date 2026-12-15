module
public import GrowthGap.PairMoments

/-! Estimates for a common range of speeds. The second moments of
commutator errors are small even when the walk is long. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : Finset G} {u : Plan} {D j k m n : ℕ} {a b : ℝ} {M H : MixedDetector S u D}

theorem tiny_pow (D m n : ℕ) : tiny D m ^ n = tiny D (m*n) := by
  rw [tiny,tiny,pow_mul,inv_pow]

theorem tiny_prod (D m n : ℕ) : tiny D m * tiny D n = tiny D (m+n) := by
  rw [tiny,tiny,tiny,pow_add,mul_inv]

namespace Sized
variable (h : Sized u D)
include h

theorem tiny_one (n : ℕ) : tiny D n ≤ 1 :=
  (h.tiny_mono (Nat.zero_le n)).trans_eq (by simp [tiny])

theorem tiny_charge (e : k+m < n) (le : a ≤ D) :
    a*((D:ℝ)^k * tiny D n) ≤ tiny D m := by
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h.tiny_gap (m := k+m) e le) (by positivity)).trans
    (h.tiny_pay le_rfl)

theorem power_gap (e : m < n) (le : a ≤ D) :
    a*(D:ℝ)^m ≤ (D:ℝ)^n :=
  (mul_le_mul_of_nonneg_right le (by positivity)).trans
    ((pow_succ' _ _).symm.le.trans (pow_le_pow_right₀ h.rd1 e))

theorem power_charge (e : m < n) (le : a ≤ D) (p : 0 ≤ b) :
    a*((D:ℝ)^m * b) ≤ (D:ℝ)^n*b := by
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h.power_gap e le) p

end Sized

namespace Observes
variable (v : Observes M H)
include v

theorem cap_sq (le : j ≤ M.cap) : (j:ℝ) ≤ (H.a*D)^2 :=
  (Nat.cast_le.mpr le).trans (M.cap_le.trans (pow_le_pow_left₀ M.ap.le v.speed _))

theorem quiet_cost (le : j ≤ M.cap) : 4*j*H.eta 6000^2 ≤ tiny D 11990 := by
  have p := H.ap
  have f : H.a * H.eta 6000 = tiny D 6000 := by rw [H.eta_eq,mul_inv_cancel_left₀ p.ne']
  calc
    _ ≤ 4*((H.a*D)^2 * H.eta 6000^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (v.cap_sq le) (sq_nonneg _))
        (by norm_num)
    _ = 4*((D:ℝ)^2 * tiny D 12000) := by
      rw [← mul_pow,mul_right_comm H.a,f,mul_comm (tiny D 6000),mul_pow,tiny_pow]
    _ ≤ _ := M.h.tiny_charge (by decide) (by linarith only [M.h.rlarge])

theorem quiet_second (small : M.B ⊆ S^(u.peak D)) (F : Motion H.P.dom ι (u.window D))
    (le : j ≤ M.cap) (b : ∀ s ∈ M.B, F.q s ≤ H.eta 6000) :
    (M.R.law.walk j).avg (fun x => F.q x ^ 2) ≤ tiny D 11990 :=
  (M.second small H F le b).trans (v.quiet_cost le)

theorem flux_walk (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg (fun x => H.Z.flux x ^ 2) ≤ tiny D 11990 :=
  v.quiet_second small H.Z.conjugation le v.flux

theorem q_walk (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg (fun x => H.O.q x ^ 2) ≤ (D:ℝ)^10*H.a^2 := by
  apply (M.second small H H.O.motion le v.size).trans
  calc
    _ ≤ 4*(H.a*D)^2*((D:ℝ)^3)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (v.cap_sq le) (by norm_num))
        (sq_nonneg _)
    _ = 4*((D:ℝ)^8*H.a^2) := by ring
    _ ≤ _ := M.h.power_charge (by decide) (by linarith only [M.h.rlarge]) (sq_nonneg _)

theorem q_fourth (small : M.B ⊆ S^(u.peak D)) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg (fun x => H.O.q x ^ 4) ≤ (D:ℝ)^20*H.a^4 := by
  apply (M.fourth small H H.O.motion le v.size).trans
  calc
    _ ≤ 304*((H.a*D)^2)^2*((D:ℝ)^3)^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (v.cap_sq le_rfl) _) (by norm_num)) (by positivity)
    _ = 304*((D:ℝ)^16*H.a^4) := by ring
    _ ≤ _ := M.h.power_charge (by decide) (by linarith only [M.h.rlarge]) (by positivity)

end Observes
end BGT.Gap
