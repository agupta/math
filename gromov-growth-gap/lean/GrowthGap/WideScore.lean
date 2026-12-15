module
public import GrowthGap.TriangleBalance

/-! Control on all letters under a relative bound for the square
of the alphabet. The covariance motion has the same two short
product inequalities as the original cocycle. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R : Law G} {r N m n i l : ℕ} {S T : Finset G} {τ ρ α δ A : ℝ} {W : Window P ι r}

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem triangle_score_diff (dom : R.Dominated P) (hl : l ≤ N) {x y : G} (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    O.triangleScore R l x ≤ 2*(O.triangleScore R l (x*y)+O.triangleScore R l y) := by
  have a := in_power O.unit hx O.pos
  have b := in_power O.unit hy O.pos
  have t : O.q x ^ 2 ≤ 2*(O.q (x*y)^2+O.q y^2) := O.motion.diff_sq a b
  have e := (O.both _ (O.triangle R l).cov_hermitian (O.valid_triangle dom hl)).diff_sq a b
  rw [O.both_sq,O.both_sq,O.both_sq] at e
  unfold triangleScore triangleErr
  linarith only [t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg l)]

theorem triangle_score_mul (dom : R.Dominated P) (hl : l ≤ N) {x y : G} (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    O.triangleScore R l (x*y) ≤ 2*(O.triangleScore R l x+O.triangleScore R l y) := by
  have a := in_power O.unit hx O.pos
  have b := in_power O.unit hy O.pos
  have sq {J : Type} [Fintype J] [DecidableEq J] (F : Motion P.dom J N) :
      F.q (x*y)^2 ≤ 2*(F.q x^2+F.q y^2) := by
    exact (pow_le_pow_left₀ (len_nn _) (F.subadd a b) 2).trans
      (by linarith only [sq_nonneg (F.q x-F.q y)])
  have t : O.q (x*y)^2 ≤ 2*(O.q x^2+O.q y^2) := sq O.motion
  have e := sq (O.both _ (O.triangle R l).cov_hermitian (O.valid_triangle dom hl))
  rw [O.both_sq,O.both_sq,O.both_sq] at e
  unfold triangleScore triangleErr
  linarith only [t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg l)]

theorem triangle_score_uniform (dom : R.Dominated P) (hl : l ≤ N) (s : Alphabet S) (sub : S ⊆ P.dom)
    {K : ℕ} (size : (S^2).card ≤ K*S.card)
    {z : G} (hz : z ∈ S^2) :
    O.triangleScore R l z ≤ 16*K*(Choice.flat (s.power 2)).law.avg (O.triangleScore R l) := by
  have t {x} (hx : x ∈ S) := square_uniform s size (O.triangleScore R l) (O.triangleScore_nn R l)
    (fun _ hx _ hy => O.triangle_score_diff dom hl (sub hx) (sub hy)) hx
  rw [sq] at hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  linarith only [O.triangle_score_mul dom hl (sub hx) (sub hy),t hx,t hy]

end Orbit

theorem Trial.pair_controlled (s : Alphabet S)
    (L : Trial W (Choice.flat (s.power 2)).law T m n τ ρ)
    (ap : 0 < α) (dp : 0 ≤ δ) (rp : 2*ρ ≤ α) (hi : i < m)
    (lim : 32 ≤ α*τ*(speed i*δ)^2) {B : Choice T}
    (opt : ∀ A, (1+α)*L.value i A < L.value (i+1) B) (lp : 0 < l) (hl : l ≤ r)
    {D : ℕ} (size : (S^2).card ≤ D*S.card) (big : 200 ≤ (D:ℝ)) :
    ∃ (A : Choice T)
      (O : Orbit (A.law.blend (Choice.flat (s.power 2)).law i) ι r (D*speed i) δ),
      O.Controlled l α D := by
  obtain ⟨A,h,lazy,act⟩ := L.triangle_balance ap dp rp hi lim opt lp hl
  let Q := (Choice.flat (s.power 2)).law
  let O := h.orbit
  refine ⟨A,Orbit.resize_controlled (O := O) (l := l) ⟨lazy,h.active,by rw [A.dom]; exact act,?_⟩ big⟩
  have sub : S ⊆ (A.law.blend Q i).dom := fun _ hx =>
    mem_union_right _ (show _ ∈ S^2 from in_power s.unit hx (by decide))
  intro z hz
  have a := A.law.blend_right Q i (O.triangleScore_nn A.law l)
  have e := O.triangleScore_avg (Law.blend_dominated A.law Q i) lp (show l ≤ 2*r by omega)
  have c : Q.avg (O.triangleScore A.law l) ≤ 6*speed i^2 := by
    linarith only [a,mul_le_mul_of_nonneg_left e (sq_nonneg (speed i))]
  apply (O.triangle_score_uniform (Law.blend_dominated A.law Q i) hl s sub size hz).trans
  change 16*(D:ℝ)*Q.avg (O.triangleScore A.law l) ≤ _
  linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg D)]

end BGT.Walks
