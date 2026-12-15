module
public import GrowthGap.SignalDetector

/-! Rotations of a projected space and commutators as local motions. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {N n : ℕ} {S T : Finset G} {x y : G} {a : ℝ}

namespace Motion
variable (F : Motion S ι N)

theorem nn (x : G) : 0 ≤ F.q x := len_nn _
theorem one : F.q 1 = 0 := by rw [q,F.zero,len_zero]

theorem inv_q (h : x ∈ S^N) : F.q x⁻¹ = F.q x := by
  have t := F.change h (inv_power F.inv h)
  rw [mul_inv_cancel,F.zero,zero_sub] at t
  unfold q
  rw [← F.isometry x (F.b x⁻¹),← t,len_neg]

theorem power_bound (hn : n ≤ N) (sub : T ⊆ S) (hx : x ∈ T^n)
    (bound : ∀ t ∈ T, F.q t ≤ a) : F.q x ≤ (n:ℝ)*a := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at hx
    simp [hx,F.one]
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨y,hy,s,hs,rfl⟩ := mem_mul.mp hx
    have le : n ≤ N := by omega
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (F.subadd (pow_subset_pow_right F.unit le (pow_subset_pow_left sub hy))
      (in_power F.unit (sub hs) F.pos)).trans (add_le_add (ih le hy) (bound _ hs))

def restrict (t : Gap.Alphabet T) (p : 0 < n) (sub : T^n ⊆ S^N) : Motion T ι n where
  act := F.act
  b := F.b
  pos := p
  unit := t.unit
  inv := t.inv
  zero := F.zero
  join _ hx _ hy := F.add (sub hx) (sub hy)

end Motion

namespace Orbit
variable {P : Law G} {A δ : ℝ} (O : Orbit P ι N A δ)
  (Q : Matrix ι ι ℝ) (val : ∀ v, O.Valid (Q *ᵥ v))

theorem rows_sub (x y : G) :
    (O.rows Q val).b x - (O.rows Q val).b y = table (O.U x*Q-O.U y*Q) := by
  have e (x : G) (i j : ι) : (O.U x * Q) i j = Q ((O.act x).symm i) j :=
    Local.Paths.shift_apply (O.act x) (fun k => Q k j) i
  funext i
  simp only [rows,Motion.fromVector,table,Pi.sub_apply,Local.Paths.shift_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,Equiv.refl_symm,Equiv.refl_apply,
    sub_sub_sub_cancel_right,Matrix.sub_apply,e]

theorem rows_sq (x : G) :
    (O.rows Q val).q x^2 = ∑ j, len (O.U x *ᵥ (fun i => Q i j) - (fun i => Q i j))^2 := by
  rw [Motion.q,len_sq,normSq,Fintype.sum_prod_type,sum_comm]
  simp only [rows,Motion.fromVector,table,Pi.sub_apply,Local.Paths.shift_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,Equiv.refl_symm,Equiv.refl_apply,
    U,len_sq,normSq]

theorem rows_pair (x y : G) (v : ι → ℝ) (fix : Q *ᵥ v = v) :
    len (O.U x *ᵥ v - O.U y *ᵥ v) ≤
      len ((O.rows Q val).b x - (O.rows Q val).b y) * len v := by
  rw [O.rows_sub]
  have e := op_len (len_nn (table (O.U x*Q-O.U y*Q))) (op_of_mass (table_len _).ge) v
  rwa [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,fix] at e

end Orbit

namespace Slice
variable {P : Law G} {A δ ε : ℝ} {d : ℕ}
  {O : Orbit P ι N A δ} (Z : Slice O d ε)

theorem fixed_col (j : ι) : Z.Fixed (fun i => Z.Q i j) := by
  have h := Z.fixed (Pi.single j 1)
  rw [mulVec_single_one] at h
  exact h

theorem near_mass (h : Z.Near x a) :
    (O.rows Z.Q Z.valid).q x ^ 2 ≤ a^2*mass Z.Q := by
  rw [O.rows_sq]
  have e := sum_le_sum (s := univ) (fun j _ =>
    pow_le_pow_left₀ (len_nn _) (h _ (Z.fixed_col j)) 2)
  apply e.trans
  simp only [mul_pow,len_sq,normSq,← mul_sum]
  rw [sum_comm]
  exact le_rfl

theorem hermitian : Z.Q.IsHermitian := by
  rw [Matrix.IsHermitian,← Matrix.star_eq_conjTranspose,Z.st]

def rotation := O.rows Z.Q Z.valid
def conjugation := O.both Z.Q Z.hermitian Z.valid
def flux (x : G) := Z.conjugation.q x
def turn (x : G) := Z.rotation.q x
def apart (x y : G) := len (Z.rotation.b x - Z.rotation.b y)
def sep (x y : G) := len (Z.c x - Z.c y)

theorem flux_sq (x : G) : Z.flux x^2 = mass (O.U x * Z.Q - Z.Q * O.U x) :=
  O.both_sq _ _ _

theorem flux_nn (x : G) : 0 ≤ Z.flux x := len_nn _
theorem turn_nn (x : G) : 0 ≤ Z.turn x := len_nn _

theorem commute (x : G) (v : ι → ℝ) :
    len (Z.Q *ᵥ O.U x *ᵥ v - O.U x *ᵥ Z.Q *ᵥ v) ≤ Z.flux x*len v := by
  have e := op_len (Z.flux_nn x) (op_of_mass (Z.flux_sq x).ge) v
  rwa [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,len_comm] at e

theorem fixed_leak (x : G) {v : ι → ℝ} (fix : Z.Fixed v) :
    len (O.U x *ᵥ v - Z.Q *ᵥ O.U x *ᵥ v) ≤ Z.flux x*len v := by
  have e := Z.commute x v
  rwa [show Z.Q *ᵥ v = v from fix,len_comm] at e

theorem apart_bound (x y : G) {v : ι → ℝ} (fix : Z.Fixed v) :
    len (O.U x *ᵥ v - O.U y *ᵥ v) ≤ Z.apart x y * len v :=
  O.rows_pair _ _ _ _ _ fix

theorem turn_bound (x : G) {v : ι → ℝ} (fix : Z.Fixed v) :
    len (O.U x *ᵥ v - v) ≤ Z.turn x * len v := by
  have e := Z.apart_bound x 1 fix
  rwa [(Z.valid_of_fixed fix).1,apart,Z.rotation.zero,sub_zero] at e

theorem dist_pair (x y : G) : Z.apart x y ≤ Z.turn x + Z.turn y := len_sub _ _
theorem sep_pair (x y : G) : Z.sep x y ≤ Z.d x + Z.d y := len_sub _ _

end Slice
end BGT.Walks
