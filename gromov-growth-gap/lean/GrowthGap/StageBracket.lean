module
public import GrowthGap.StageAngle

/-! Uniform commutator estimates for short words in an active alphabet.
The speed in the denominator is needed for use on later stages. -/

@[expose] public noncomputable section
namespace BGT.Gap.MixedDetector
open Finset Walks
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {u : Plan} {D n : ℕ} (M : MixedDetector S u D) {x y z : G} {r : ℝ}

theorem flux_active {s : G} (hs : s ∈ M.B) : M.Z.flux s ≤ M.eta 8000 := by
  apply le_of_sq_le_sq _ (M.eta_pos _).le
  rw [M.Z.flux_sq]
  exact M.Z.active_comm s (by rwa [M.R.dom])

theorem flux_single {s : G} (hs : s ∈ M.P.dom) : M.Z.flux s ≤ tiny D 8000 := by
  apply le_of_sq_le_sq _ (M.h.tiny_pos _).le
  rw [M.Z.flux_sq]
  exact M.Z.total_comm s hs

theorem inside (hx : x ∈ M.B^n) (hn : n ≤ D^2) :
    x ∈ M.P.dom^(u.window D) :=
  M.O.pad (pow_subset_pow_left M.active hx) (hn.trans (M.h.radius_pow (by decide)))

theorem short_q (hx : x ∈ M.B^n) (hn : n ≤ D^2) : M.O.q x ≤ (D:ℝ)^3 := by
  have e : (n:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast hn
  have b := M.O.motion.power_bound (hn.trans (M.h.radius_pow (by decide)))
    M.active hx (fun _ hs => M.active_short hs)
  exact b.trans ((mul_le_mul e (by linarith only [M.h.rlarge] : 13 ≤ (D:ℝ))
    (by norm_num) (sq_nonneg _)).trans_eq (pow_succ _ 2).symm)

theorem short_flux (hx : x ∈ M.B^n) (hn : n ≤ D^2) : M.Z.flux x ≤ M.eta 7998 := by
  have e : (n:ℝ) ≤ (D:ℝ)^2 := by exact_mod_cast hn
  exact (M.Z.conjugation.power_bound (hn.trans (M.h.radius_pow (by decide)))
    M.active hx (fun _ hs => M.flux_active hs)).trans
      ((mul_le_mul_of_nonneg_right e (M.eta_pos _).le).trans (M.eta_pay (by decide)))

include M in
theorem slack : 6*D ≤ D^2 := by
  have a := M.h.large
  rw [sq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem bracket_angle (hx : x ∈ M.B^D) (hy : y ∈ M.B^D)
    (ax : M.Z.Near x r) (ay : M.Z.Near y r) (rp : 0 ≤ r) :
    M.Z.Near ((y*x)⁻¹*(x*y)) (2*r^2 + 2*(M.Z.flux x + M.Z.flux y)) := by
  have e := M.slack
  exact M.Z.bracket_near (M.inside hx (by omega)) (M.inside hy (by omega))
    (M.inside (mem_power hx hy) (by omega)) (M.inside (mem_power hy hx) (by omega)) ax ay rp

theorem twist_angle (hx : x ∈ M.B^D) (hy : y ∈ M.B^D) (hz : z ∈ M.B^D)
    (ax : M.Z.Near x r) (ay : M.Z.Near y r) (rp : 0 ≤ r) :
    M.Z.Near (twist x y z) (2*r^2 + M.eta 7900) := by
  have e := M.slack
  have br := mem_power (inv_power M.alpha.inv (mem_power hy hx)) (mem_power hx hy)
  have f := M.inside hz (by omega)
  have p := M.Z.flux_nn x
  have q := M.Z.flux_nn y
  apply M.Z.near_mono (M.Z.sandwich_near f f (M.inside br (by omega))
    (M.inside (mem_power br hz) (by omega)) (M.Z.align_self _) (M.bracket_angle hx hy ax ay rp)
    (by positivity))
  linarith only [M.short_flux hx (by omega),M.short_flux hy (by omega),
    M.short_flux hz (by omega),M.eta_gap (by decide : 7900 < 7998)
      (by linarith only [M.h.rlarge] : 6 ≤ (D:ℝ))]

theorem twist_small (hx : x ∈ M.B^D) (hy : y ∈ M.B^D) (hz : z ∈ M.B^D)
    (ax : M.Z.Near x (M.eta 7000)) (ay : M.Z.Near y (M.eta 7000)) :
    M.Z.Near (twist x y z) (M.eta 7000) ∧ M.Z.d (twist x y z) ≤ M.eta 6900 := by
  have e := M.slack
  have ep := (M.eta_pos 7000).le
  have a : 2*M.eta 7000^2 + M.eta 7900 ≤ M.eta 7000 := by
    linarith only [M.eta_sq (by decide : 0 < 7000),ep,M.eta_gap (by decide : 7000 < 7900)
      (by linarith only [M.h.rlarge] : 2 ≤ (D:ℝ))]
  refine ⟨M.Z.near_mono (M.twist_angle hx hy hz ax ay ep) a,?_⟩
  have ang := M.Z.near_mono (M.bracket_angle hx hy ax ay ep) (b := M.eta 7000) (by
    linarith only [a,M.short_flux hx (by omega),M.short_flux hy (by omega),
      M.eta_gap (by decide : 7900 < 7998) (by linarith only [M.h.rlarge] : 4 ≤ (D:ℝ))])
  have br := mem_power (inv_power M.alpha.inv (mem_power hy hx)) (mem_power hx hy)
  have tw := twist_mem M.alpha.inv hx hy hz
  have small {t : G} {l : ℕ} (ht : t ∈ M.B^l) (le : l ≤ D^2) : M.Z.flux t ≤ M.eta 7000 :=
    (M.short_flux ht le).trans (M.eta_mono (by decide))
  have b := M.Z.bracket_size (M.inside hx (by omega)) (M.inside hy (by omega))
    (M.inside (mem_power hy hx) (by omega)) (M.inside br (by omega)) ax ay ep
  apply (M.Z.conj_size (M.inside br (by omega)) (M.inside hz (by omega))
    (M.inside tw (by omega)) ang ep).trans
  apply le_trans (b := 8*(M.eta 7000*(D:ℝ)^3)) _ (M.eta_charge (by decide)
    (by linarith only [M.h.rlarge]))
  have pay {t w : G} {l m : ℕ} (ht : t ∈ M.B^l) (hw : w ∈ M.B^m)
      (l1 : l ≤ D^2) (m1 : m ≤ D^2) :
      M.Z.flux t * M.O.q w ≤ M.eta 7000*(D:ℝ)^3 :=
    mul_le_mul (small ht l1) (M.short_q hw m1) (M.O.motion.nn _) ep
  have cost {w : G} (hw : w ∈ M.B^D) : M.eta 7000*M.O.q w ≤ M.eta 7000*(D:ℝ)^3 :=
    mul_le_mul_of_nonneg_left (M.short_q hw (by omega)) ep
  unfold twist at tw
  linarith only [b,pay hx hy (by omega) (by omega),pay hy hx (by omega) (by omega),
    pay (mem_power hy hx) br (by omega) (by omega),pay br hz (by omega) (by omega),
    pay hz tw (by omega) (by omega),cost hx,cost hy,cost hz]

end BGT.Gap.MixedDetector
