module
public import GrowthGap.StageMotion

/-! Local affine estimates with the actual Hilbert–Schmidt errors of
the particular factors. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {N d : ℕ} {P : Law G} {A δ ε : ℝ} {O : Orbit P ι N A δ}

omit [DecidableEq ι] in
theorem abs_len_diff (x y : ι → ℝ) : |len x - len y| ≤ len (x-y) :=
  abs_sub_le_iff.mpr ⟨len_diff _ _,(len_diff _ _).trans_eq (len_comm _ _)⟩

namespace Slice
variable (Z : Slice O d ε) {x y z : G} {a b : ℝ}

theorem projected (x : G) : Z.d x ≤ O.q x := Z.shrink _

theorem affine (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N) :
    len (Z.c (x*y) - (Z.c x + O.U x *ᵥ Z.c y)) ≤ Z.flux x*O.q y := by
  rw [← sub_sub,Z.c_diff (O.pad hx (by omega)) (O.pad hy (by omega))]
  exact Z.commute _ _

theorem step (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N) :
    len (Z.c (x*y)-Z.c x) ≤ Z.d y+Z.flux x*O.q y := by
  have t := Z.affine hx hy
  rw [← sub_sub] at t
  have e := (len_diff _ _).trans t
  rw [O.isometry] at e
  exact sub_le_iff_le_add'.mp e

theorem radius_step (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N) :
    |Z.d (x*y) - Z.d x| ≤ Z.d y+Z.flux x*O.q y :=
  (abs_len_diff _ _).trans (Z.step hx hy)

theorem product (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N) :
    Z.d (x*y) ≤ Z.d x+Z.d y+Z.flux x*O.q y := by
  linarith only [(abs_le.mp (Z.radius_step hx hy)).2]

theorem quotient (hx : x ∈ P.dom^N) (hxy : x⁻¹*y ∈ P.dom^N) :
    |Z.d (x⁻¹*y)-len (Z.c y-Z.c x)| ≤ Z.flux x*O.q (x⁻¹*y) := by
  have t := Z.affine hx hxy
  rw [mul_inv_cancel_left,← sub_sub] at t
  have e := (abs_len_diff _ _).trans t
  rwa [O.isometry,abs_sub_comm] at e

theorem affine_near (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (ax : Z.Near x a) (ap : 0 ≤ a) :
    len (Z.c (x*y)-(Z.c x+Z.c y)) ≤ (Z.flux x+a)*O.q y := by
  apply (len_chain _ (Z.c x + O.U x *ᵥ Z.c y) _).trans
  rw [add_sub_add_left_eq_sub,add_mul]
  exact add_le_add (Z.affine hx hy) ((ax _ (Z.fixed_c _)).trans
    (mul_le_mul_of_nonneg_left (Z.projected _) ap))

theorem bracket_size (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (yx : y*x ∈ P.dom^N) (br : (y*x)⁻¹*(x*y) ∈ P.dom^N)
    (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) :
    Z.d ((y*x)⁻¹*(x*y)) ≤ (Z.flux x+a)*O.q y + (Z.flux y+a)*O.q x +
      Z.flux (y*x)*O.q ((y*x)⁻¹*(x*y)) := by
  have e := len_chain (Z.c (x*y)) (Z.c x + Z.c y) (Z.c (y*x))
  rw [len_comm (Z.c x + Z.c y),add_comm (Z.c x)] at e
  have t := Z.affine_near hx hy ax ap
  rw [add_comm (Z.c x)] at t
  linarith only [e,t,Z.affine_near hy hx ay ap,(abs_le.mp (Z.quotient yx br)).2]

theorem conj_size (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (conj : y⁻¹*(x*y) ∈ P.dom^N) (ax : Z.Near x a) (ap : 0 ≤ a) :
    Z.d (y⁻¹*(x*y)) ≤ Z.d x + (Z.flux x+a)*O.q y + Z.flux y*O.q (y⁻¹*(x*y)) := by
  have t := len_chain (Z.c (x*y)) (Z.c x + Z.c y) (Z.c y)
  rw [add_sub_cancel_right] at t
  have q := (abs_le.mp (Z.quotient hy conj)).2
  unfold Slice.d at *
  linarith only [t,q,Z.affine_near hx hy ax ap]

/-- Comparison of rotations on the projected space. -/
def Aligned (x y : G) (a : ℝ) : Prop :=
  ∀ v, Z.Fixed v → len (O.U x *ᵥ v - O.U y *ᵥ v) ≤ a*len v

theorem align_self (x) : Z.Aligned x x 0 := by intro v _; simp

theorem align_pair (x y : G) : Z.Aligned x y (Z.turn x + Z.turn y) :=
  fun _ fix => (Z.apart_bound _ _ fix).trans
    (mul_le_mul_of_nonneg_right (Z.dist_pair _ _) (len_nn _))

theorem align_right (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N) (hz : z ∈ P.dom^N)
    (pair : Z.Aligned x y a) (ap : 0 ≤ a) :
    Z.Aligned (x*z) (y*z) (a+2*Z.flux z) := by
  intro v hv
  let w := O.U z *ᵥ v
  let p := Z.Q *ᵥ w
  rw [(Z.valid_of_fixed hv).2 _ hx _ hz,(Z.valid_of_fixed hv).2 _ hy _ hz]
  have e := (pair _ (Z.fixed w)).trans
    (mul_le_mul_of_nonneg_left ((Z.shrink w).trans_eq (O.isometry z _)) ap)
  have f := len_chain (O.U x *ᵥ w) (O.U x *ᵥ p) (O.U y *ᵥ w)
  have g := len_chain (O.U x *ᵥ p) (O.U y *ᵥ p) (O.U y *ᵥ w)
  rw [← mulVec_sub,O.isometry] at f g
  rw [len_comm p] at g
  have l : len (w-p) ≤ Z.flux z*len v := Z.fixed_leak z hv
  change len (O.U x *ᵥ p - O.U y *ᵥ p) ≤ a*len v at e
  change len (O.U x *ᵥ w - O.U y *ᵥ w) ≤ _
  linarith only [e,f,g,l]

theorem sandwich_near (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (hz : z ∈ P.dom^N) (zy : z*y ∈ P.dom^N)
    (pair : Z.Aligned x y b) (near : Z.Near z a) (ap : 0 ≤ a) :
    Z.Near (x⁻¹*(z*y)) (a+b+2*Z.flux y) := by
  apply Z.near_pair hx zy
  intro v hv
  rw [(Z.valid_of_fixed hv).2 _ hz _ hy]
  have t := len_chain (O.U x *ᵥ v) (O.U y *ᵥ v) (O.U z *ᵥ O.U y *ᵥ v)
  rw [len_comm (O.U y *ᵥ v)] at t
  have e := Z.near_off near ap (O.U y *ᵥ v)
  rw [O.isometry] at e
  linarith only [t,pair _ hv,e,Z.fixed_leak y hv]

theorem bracket_near (hx : x ∈ P.dom^N) (hy : y ∈ P.dom^N)
    (xy : x*y ∈ P.dom^N) (yx : y*x ∈ P.dom^N)
    (ax : Z.Near x a) (ay : Z.Near y a) (ap : 0 ≤ a) :
    Z.Near ((y*x)⁻¹*(x*y)) (2*a^2+2*(Z.flux x+Z.flux y)) := by
  apply Z.near_pair yx xy
  intro v hv
  let e := fun g k => O.U g *ᵥ (O.U k *ᵥ v - v) - (O.U k *ᵥ v - v)
  have eq : O.U (y*x) *ᵥ v - O.U (x*y) *ᵥ v = e y x - e x y := by
    rw [(Z.valid_of_fixed hv).2 _ hy _ hx,(Z.valid_of_fixed hv).2 _ hx _ hy]
    unfold e
    rw [mulVec_sub,mulVec_sub]
    abel
  have second {g k} (ag : Z.Near g a) (ak : Z.Near k a) :
      len (e g k) ≤ (a^2+2*Z.flux k)*len v := by
    have t := Z.near_off ag ap (O.U k *ᵥ v - v)
    rw [mulVec_sub Z.Q,show Z.Q *ᵥ v = v from hv,sub_sub_sub_cancel_right] at t
    unfold e
    linarith only [t,mul_le_mul_of_nonneg_left (ak v hv) ap,Z.fixed_leak k hv]
  rw [eq]
  exact (len_sub _ _).trans (by linarith only [second ay ax,second ax ay])

end Slice
end BGT.Walks
