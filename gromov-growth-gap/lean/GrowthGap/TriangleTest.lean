module
public import GrowthGap.TriangleCut

/-! The capped information test with a direct scalar-variance threshold.
A constant active share suffices. The resulting reciprocal variance
is proportional to the entropy budget per dyadic scale. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Real
open scoped Pointwise

theorem triangle_gain {j k A δ e : ℝ} (jp : 1 ≤ j) (kp : 1 ≤ k) (p : 0 ≤ δ)
    (share : 1/10^10 ≤ 32*e) (drift : j*sqrt k*δ ≤ 1/10^15)
    (width : A ≤ sqrt k/10^15) :
    k/10^12 ≤ k*(e - 2*δ - 2*sqrt k*δ) - 2*sqrt k*(j*k*δ + A) := by
  have kp' : 0 < k := by linarith
  have r : 1 ≤ sqrt k := by simpa using sqrt_le_sqrt kp
  have a : sqrt k*δ ≤ 1/10^15 := by
    rw [mul_assoc] at drift
    exact (le_mul_of_one_le_left (by positivity) jp).trans drift
  have b : δ ≤ 1/10^15 := (le_mul_of_one_le_left p r).trans a
  have c : sqrt k*A ≤ k/10^15 := by
    have d := mul_le_mul_of_nonneg_left width (sqrt_nonneg k)
    rwa [← mul_div_assoc,← sq,sq_sqrt kp'.le] at d
  linarith only [c,kp',mul_le_mul_of_nonneg_left share kp'.le,
    mul_le_mul_of_nonneg_left a kp'.le,mul_le_mul_of_nonneg_left b kp'.le,
    mul_le_mul_of_nonneg_left drift kp'.le]

theorem triangle_price {r j k E : ℝ} (rp : 0 < r) (jp : 1 ≤ j) (kp : 0 < k)
    (big : r ≤ j) (large : r^3 ≤ j) (low : j*E ≤ r/10^40) :
    let θ := (r/10^20)/(j*k)
    E + θ^2*(2*k*(1000/r))*(50*(k+j*k)) +
      θ^2*(904*k^2) + 12000000*θ^4*k^2*(j*k)^2 < θ*(k/10^12) := by
  intro θ
  have j1 : 0 < j := by linarith
  have gain : j*(θ*(k/10^12)) = r/10^32 := by unfold θ; field_simp
  have a : j*(θ^2*(2*k*(1000/r))*(50*(k+j*k))) ≤ r/10^34 := by
    unfold θ
    field_simp
    linarith only [jp]
  have b : j*(θ^2*(904*k^2)) ≤ r/10^34 := by
    unfold θ
    field_simp
    linarith only [rp,big]
  have c : j*(12000000*θ^4*k^2*(j*k)^2) ≤ r/10^34 := by
    unfold θ
    field_simp
    linarith only [large,jp]
  apply lt_of_mul_lt_mul_left _ j1.le
  linarith only [gain,a,b,c,rp,low]

namespace Orbit
variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R Q : Law G} {N k j r : ℕ} {A δ : ℝ} (O : Orbit P ι N A δ)

theorem signal_of_level (dom : R.Dominated P) (sym : P.Symm) (sub : Q.dom ⊆ P.dom)
    (rp : 0 < r) (kp : 0 < k) (rj : r^3 ≤ j) (room : 2*(k+j*k) ≤ N)
    (share : 1/10^10 ≤ 32*R.avg (fun s => O.q s^2))
    (drift : (j:ℝ)*sqrt k*δ ≤ 1/10^15) (width : A ≤ sqrt k/10^15)
    (low : (j:ℝ)*((P.noise Q (k+j*k)).entropy - (P.noise Q (j*k)).entropy) ≤ (r:ℝ)/10^40) :
    ¬ (O.marks R k).Flat (1000/(r:ℝ)) := by
  have rj' := (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans rj
  have jp := rp.trans_le rj'
  have jr : 1 ≤ (j:ℝ) := by exact_mod_cast jp
  have kr : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have big : A^2 ≤ k :=
    (pow_le_pow_left₀ O.ap (width.trans
      (div_le_self (sqrt_nonneg _) (by norm_num))) 2).trans_eq (sq_sqrt (Nat.cast_nonneg _))
  let θ := ((r:ℝ)/10^20)/((j:ℝ)*k)
  have th : 0 ≤ θ := by unfold θ; positivity
  intro small
  have test := O.test_cost_of_flat dom sym sub kp big
    (Nat.le_mul_of_pos_left k jp) room (by positivity) small th
  rw [Nat.cast_mul] at test
  have gain := triangle_gain jr kr O.dp share drift width
  have price := triangle_price (Nat.cast_pos.mpr rp) jr (Nat.cast_pos.mpr kp)
    (Nat.cast_le.mpr rj') (by exact_mod_cast rj) low
  exact price.not_ge ((mul_le_mul_of_nonneg_left gain th).trans test)

theorem signal_of_entropy {b m : ℕ}
    (dom : R.Dominated P) (sym : P.Symm) (sub : Q.dom ⊆ P.dom)
    (rp : 0 < r) (kp : 0 < k) (mp : 0 < m) (rb : r^3 ≤ b)
    (room : 2*(k+b*2^m*k) ≤ N)
    (share : 1/10^10 ≤ 32*R.avg (fun s => O.q s^2))
    (drift : ((b*2^m:ℕ):ℝ)*sqrt k*δ ≤ 1/10^15) (width : A ≤ sqrt k/10^15)
    (cap : (P.noise Q (b*2^m*k)).entropy ≤
      (P.noise Q (b*k)).entropy + (m:ℝ)*((r:ℝ)/10^41)) :
    ¬ (O.marks R k).Flat (1000/(r:ℝ)) := by
  let E := fun a => (P.noise Q (a*k)).entropy
  obtain ⟨j,lo,hj,c⟩ := Gap.entropy_block E ((pow_pos rp _).trans_le rb) mp
    (by positivity : 0 ≤ (r:ℝ)/10^41) cap
  unfold E at c
  rw [Nat.succ_mul,add_comm (j*k)] at c
  apply O.signal_of_level dom sym sub rp kp (rb.trans lo) _ share _ width
  · linarith only [c,Nat.cast_nonneg (α := ℝ) r]
  · exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _)).trans room
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (sqrt_nonneg _)) O.dp) drift

end Orbit
end BGT.Walks
