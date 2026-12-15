module
public import GrowthGap.SignalInformation

/-! A capped test against the displacement of the observed product.
Only the noise part of the tail estimate uses independence. -/

@[expose] public noncomputable section
namespace BGT.Walks.Orbit
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R Q Y : Law G} {N n k : ℕ} {A δ t θ : ℝ} (O : Orbit P ι N A δ)

def capped (R : Law G) (θ : ℝ) (w : List G) (z : G) := min (θ*(O.Z R w ⬝ᵥ O.b z)) 1

theorem cap_point (v : ι → ℝ) (tp : 0 ≤ θ) {x y : G}
    (hx : x ∈ P.dom^(4*N)) (hy : y ∈ P.dom^(4*N)) :
    θ*(v ⬝ᵥ O.b (x*y)) - θ^2*(len v^4+O.q x^4) -
      8*θ^4*len v^4*O.q y^4 ≤ min (θ*(v ⬝ᵥ O.b (x*y))) 1 := by
  have b : θ*(v ⬝ᵥ O.b (x*y)) ≤ θ*len v*O.q x + θ*len v*O.q y := by
    have e : len (O.b (x*y)) ≤ O.q x + O.q y := by
      rw [O.add hx hy]
      exact (len_add _ _).trans_eq (by rw [O.isometry]; rfl)
    rw [← mul_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((dot_le _ _).trans
      (mul_le_mul_of_nonneg_left e (len_nn _)))) tp
  have a := mul_nonneg (sq_nonneg θ) (sq_nonneg (len v^2 - O.q x^2))
  exact le_trans (by linarith only [a]) (cap_tail b)

theorem cap_avg (R : Law G) (tp : 0 ≤ θ) (hk : k ≤ N) (sub : Y.dom ⊆ P.dom^(4*N)) :
    θ*((P.words k).avg fun w => Y.avg fun y => O.Z R w ⬝ᵥ O.b (w.prod*y)) -
      θ^2*((P.words k).avg (fun w => len (O.Z R w)^4)+(P.walk k).avg (fun x => O.q x^4)) -
      8*θ^4*(P.words k).avg (fun w => len (O.Z R w)^4)*Y.avg (fun y => O.q y^4) ≤
        (P.words k).avg (fun w => Y.avg fun y => O.capped R θ w (w.prod*y)) := by
  have e := (P.words k).mono (fun w hw => Y.mono fun y hy =>
    O.cap_point (O.Z R w) tp (O.pad (P.prod_mem hw) (by omega)) (sub hy))
  simp only [Law.sub,Law.const,Y.mul,Law.rmul,Law.mul,Law.add] at e
  rw [← P.words_prod]
  exact e

variable (h : R.Dominated P) (sym : P.Symm)
include h sym

omit sym in
theorem cap_upper_of_flat (Q : Law G) (n : ℕ)
    (small : (O.marks R k).Flat t) (θ : ℝ) :
    (P.words k).avg (fun w => (P.noise Q n).avg fun y => O.capped R θ w (w.prod*y)) ≤
      θ^2*(2*k*t)*(P.noise Q (k+n)).avg (fun x => O.q x^2) +
      (P.noise Q (k+n)).entropy - (P.noise Q n).entropy := by
  let c := fun z => θ^2*(2*k*t)*O.q z^2
  have test (z : G) : (P.words k).avg (fun w => Real.exp (O.capped R θ w z)) ≤
      Real.exp (c z) := by
    apply cap_test _ (fun w => θ*(O.Z R w ⬝ᵥ O.b z))
    · rw [Law.mul,← Law.mean_dot,O.Z_zero,zero_dotProduct,mul_zero]
    simp only [mul_pow,Law.mul]
    unfold c q
    rw [mul_assoc (θ^2)]
    exact mul_le_mul_of_nonneg_left (O.Z_scalar_of_flat h small _) (sq_nonneg _)
  let W := (P.words k).observed (P.noise Q n) List.prod
  have eq (f : G → ℝ) : W.avg f = (P.noise Q (k+n)).avg f := (P.noise_add Q k n f).symm
  have e := (P.words k).information_observed (P.noise Q n) List.prod _ _ test
  rw [W.entropy_congr _ eq,eq] at e
  unfold c at e
  rwa [Law.mul] at e

set_option maxHeartbeats 600000 in
theorem test_cost_of_flat (sub : Q.dom ⊆ P.dom) (kp : 0 < k) (big : A^2 ≤ k)
    (kn : k ≤ n) (room : 2*(k+n) ≤ N)
    (tp : 0 ≤ t) (small : (O.marks R k).Flat t) (hp : 0 ≤ θ) :
    θ*((k:ℝ)*(R.avg (fun s => O.q s^2) - 2*δ - 2*Real.sqrt k*δ) -
      2*Real.sqrt k*((n:ℝ)*δ + A)) ≤
      (P.noise Q (k+n)).entropy - (P.noise Q n).entropy +
      θ^2*(2*k*t)*(50*((k:ℝ)+n)) +
      θ^2*(904*(k:ℝ)^2) + 12000000*θ^4*(k:ℝ)^2*(n:ℝ)^2 := by
  let Y := P.noise Q n
  have sub' : Y.dom ⊆ P.dom^(4*N) :=
    (noise_dom sub n).trans (pow_subset_pow_right O.unit (by omega))
  have a := (O.cap_avg R hp (by omega : k ≤ N) sub').trans
    (O.cap_upper_of_flat h Q n small θ)
  have b := O.Z_observe h (by omega : k ≤ N) sub'
  have c := O.mean_noise sub (by omega : n ≤ 4*N)
  have e := O.Z_fourth h big
  have d := O.walk_fourth sym (by omega) big
  have f := O.noise_fourth sym sub (by omega) (big.trans (Nat.cast_le.mpr kn))
  have g := O.noise_second sym sub room (big.trans (Nat.cast_le.mpr (by omega)))
  rw [Nat.cast_add] at g
  have v := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ θ^2*(2*k*t))
  have cost := mul_le_mul_of_nonneg_left (add_le_add e d) (sq_nonneg θ)
  have fourth := mul_le_mul_of_nonneg_left
    (mul_le_mul e f (Law.ge _ fun _ _ => by positivity) (by positivity))
    (by positivity : 0 ≤ 8*θ^4)
  have gain := mul_le_mul_of_nonneg_left
    ((sub_le_sub_left (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ 2*Real.sqrt k))
      _).trans b) hp
  unfold Y at a gain
  linarith only [a,gain,v,cost,fourth]

theorem cap_upper (Q : Law G) (kp : 0 < k) (hk : k ≤ N) (n : ℕ)
    (tp : 0 ≤ t) (small : 4*O.hit R (O.M (2*k)) ≤ t^2) (θ : ℝ) :
    (P.words k).avg (fun w => (P.noise Q n).avg fun y => O.capped R θ w (w.prod*y)) ≤
      θ^2*(2*k*t)*(P.noise Q (k+n)).avg (fun x => O.q x^2) +
      (P.noise Q (k+n)).entropy - (P.noise Q n).entropy := by
  exact O.cap_upper_of_flat h Q n (fun v =>
    (O.marks R k).cov_all v tp ((O.marks_mass R sym kp hk h.bound).trans small)) θ

theorem test_cost (sub : Q.dom ⊆ P.dom) (kp : 0 < k) (big : A^2 ≤ k)
    (kn : k ≤ n) (room : 2*(k+n) ≤ N)
    (tp : 0 ≤ t) (small : 4*O.hit R (O.M (2*k)) ≤ t^2) (hp : 0 ≤ θ) :
    θ*((k:ℝ)*(R.avg (fun s => O.q s^2) - 2*δ - 2*Real.sqrt k*δ) -
      2*Real.sqrt k*((n:ℝ)*δ + A)) ≤
      (P.noise Q (k+n)).entropy - (P.noise Q n).entropy +
      θ^2*(2*k*t)*(50*((k:ℝ)+n)) +
      θ^2*(904*(k:ℝ)^2) + 12000000*θ^4*(k:ℝ)^2*(n:ℝ)^2 := by
  exact O.test_cost_of_flat h sym sub kp big kn room tp (fun v =>
    (O.marks R k).cov_all v tp ((O.marks_mass R sym kp (by omega) h.bound).trans small)) hp

end BGT.Walks.Orbit
