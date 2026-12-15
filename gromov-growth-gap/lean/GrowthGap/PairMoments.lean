module
public import GrowthGap.PairScale

/-! Second and fourth moments of arbitrary local motions along an
active subwalk. A previous observer may have a different alphabet.
Restriction through the ambient generators makes its local action
available on the same active subwalk. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : Finset G} {u : Plan} {D j : ℕ} {a : ℝ}

namespace MixedDetector
variable (M : MixedDetector S u D)

theorem subwalk (small : M.B ⊆ S^(u.peak D)) (H : MixedDetector S u D) :
    M.B^(digitRadius u D) ⊆ H.P.dom^(u.window D) :=
  (flatten_le M.s.unit small M.h.stretch).trans (pow_subset_pow_left H.base)

theorem R_bound (f : G → ℝ) (cost : ∀ s ∈ M.B, 0 ≤ f s) (b : ∀ s ∈ M.B, f s ≤ a)
    (n : ℕ) : M.R.law.avg (fun x => f x ^ n) ≤ a^n := by
  apply M.R.law.le
  intro s hs
  rw [M.R.dom] at hs
  exact pow_le_pow_left₀ (cost _ hs) (b _ hs) _

theorem second (small : M.B ⊆ S^(u.peak D)) (H : MixedDetector S u D)
    (F : Motion H.P.dom ι (u.window D)) (le : j ≤ M.cap)
    (b : ∀ s ∈ M.B, F.q s ≤ a) :
    (M.R.law.walk j).avg (fun x => F.q x ^ 2) ≤ 4*j*a^2 := by
  let L := F.restrict M.alpha M.h.digits_pos (M.subwalk small H)
  exact (L.walk_second M.R.sym M.R.dom.le (M.cap_room le)).trans
    (mul_le_mul_of_nonneg_left (M.R_bound F.q (fun _ _ => F.nn _) b 2) (by positivity))

theorem fourth (small : M.B ⊆ S^(u.peak D)) (H : MixedDetector S u D)
    (F : Motion H.P.dom ι (u.window D)) (le : j ≤ M.cap)
    (b : ∀ s ∈ M.B, F.q s ≤ a) :
    (M.R.law.walk j).avg (fun x => F.q x ^ 4) ≤ 304*(M.cap:ℝ)^2*a^4 := by
  let L := F.restrict M.alpha M.h.digits_pos (M.subwalk small H)
  have e := pow_le_pow_left₀ (M.R.law.avg_nn (fun _ _ => sq_nonneg _))
    (M.R_bound F.q (fun _ _ => F.nn _) b 2) 2
  rw [← pow_mul,show 2*2 = (4:ℕ) by decide] at e
  have t := M.R_bound F.q (fun _ _ => F.nn _) b 4
  have r : (j:ℝ) ≤ (M.cap:ℝ) := by exact_mod_cast le
  have p := le_self_pow₀ (Nat.one_le_cast.mpr M.cap_pos : 1 ≤ (M.cap:ℝ)) (by decide : 2 ≠ 0)
  apply (L.walk_fourth M.R.sym M.R.dom.le (M.cap_room le)).trans
  change 40*(j:ℝ)^2*M.R.law.avg (fun x => F.q x^2)^2 +
    264*j*M.R.law.avg (fun x => F.q x^4) ≤ _
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg j) r 2)
      (by positivity : 0 ≤ a^4),mul_le_mul_of_nonneg_right (r.trans p) (by positivity : 0 ≤ a^4)]

theorem active_second : M.R.law.avg (fun s => M.O.q s^2) ≤ 169 :=
  (M.R_bound M.O.q (fun _ _ => M.O.motion.nn _) (fun _ hs => M.active_short hs) 2).trans
    (by norm_num)

theorem active_energy : (D:ℝ)⁻¹ ≤ M.R.law.avg (fun s => M.Z.d s ^ 2) := by
  apply (inv_le_iff_one_le_mul₀ M.h.rdp).mpr
  apply M.energy.trans
  rw [← pow_mul,mul_comm _ (D:ℝ)]
  exact mul_le_mul_of_nonneg_right (M.h.rsmall (by decide : 400*2 ≤ 100000))
    (M.R.law.avg_nn fun _ _ => sq_nonneg _)

theorem active_size (ne : M.cap ≠ 1) (le : j ≤ M.cap) :
    (M.R.law.walk j).avg M.O.q ≤ 26*M.a/(D:ℝ)^2 := by
  have a := M.O.motion.walk_second M.R.sym M.active_dom (M.cap_window le)
  have b := a.trans (mul_le_mul_of_nonneg_left M.active_second (by positivity))
  have p := M.ap
  have dp := M.h.rdp
  apply le_of_sq_le_sq _ (by positivity)
  apply ((M.R.law.walk _).sq_le _).trans
  apply b.trans
  rw [div_pow,← pow_mul,show 2*2 = (4:ℕ) by decide]
  apply (le_div_iff₀ (by positivity)).mpr
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (by positivity : 0 ≤ (D:ℝ)^4)
  linarith only [e,M.cap_small ne]

theorem active_cross (ne : M.cap ≠ 1) (le : j ≤ M.cap) :
    2*(M.R.law.walk j).avg M.O.q *len (M.R.law.meanVec M.O.b) ≤ 208*tiny D 2 := by
  have p := M.ap
  have dp := M.h.rdp
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (M.active_size ne le) (by norm_num : (0:ℝ) ≤ 2))
    M.active_mean (len_nn _) (by positivity)).trans
  unfold tiny
  field_simp
  norm_num

end MixedDetector

/-- Conditions shared by the current and all earlier observers. -/
structure Observes (M H : MixedDetector S u D) : Prop where
  speed : M.a ≤ H.a * D
  size : ∀ s ∈ M.B, H.O.q s ≤ (D:ℝ)^3
  flux : ∀ s ∈ M.B, H.Z.flux s ≤ H.eta 6000

theorem MixedDetector.self (M : MixedDetector S u D) : Observes M M :=
  ⟨le_mul_of_one_le_right M.ap.le M.h.rd1,fun _ hs => (M.active_short hs).trans
      ((by linarith only [M.h.rlarge] : 13 ≤ (D:ℝ)).trans (le_self_pow₀ M.h.rd1 (by decide))),
    fun _ hs => (M.flux_active hs).trans (M.eta_mono (by decide))⟩

theorem Observers.observes {M : MixedDetector S u D} (L : Observers M)
    {i : Fin (u.count)} (hi : i ∈ L.I) : Observes M (L.H i) :=
  ⟨L.speed i hi,fun _ hs => (L.quiet i hi _ hs).size,fun _ hs => (L.quiet i hi _ hs).flux⟩

end BGT.Gap
