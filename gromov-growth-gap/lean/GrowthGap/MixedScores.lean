module
public import GrowthGap.MixedMotion

/-! Continuity and averaged control of the two displacement scores. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {X G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {N : ℕ} {S : Finset G} {A δ : ℝ} {l : ℕ}

theorem Law.Family.walk [TopologicalSpace X] {R : X → Law G} (p : Law.Family R)
    (n : ℕ) : Law.Family (fun x => (R x).walk n) := by
  induction n with
  | zero => exact family_const _
  | succ n ih =>
    intro f hf
    exact p _ fun s => ih _ fun y => hf (s*y)

namespace Orbit
variable (O : Orbit P ι N A δ)

def err (l : ℕ) (s : G) := mass (O.U s*O.M l-O.M l*O.U s)

def score (l : ℕ) (s : G) := O.q s ^ 2 + l*O.err l s

theorem err_nn (l : ℕ) (s : G) : 0 ≤ O.err l s := by unfold err mass; positivity

theorem score_nn (l : ℕ) (s : G) : 0 ≤ O.score l s :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (O.err_nn _ _))

theorem score_q (l : ℕ) (s : G) : O.q s ^ 2 ≤ O.score l s :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (O.err_nn _ _))

theorem score_err (l : ℕ) (s : G) : l*O.err l s ≤ O.score l s :=
  le_add_of_nonneg_left (sq_nonneg _)

theorem score_avg (hl : l ≤ 2*N) : P.avg (O.score l) ≤ 3 := by
  unfold score q err
  rw [P.add,P.mul,O.energy]
  linarith only [O.M_comm hl]

theorem score_diff (hl : l ≤ N) {x y : G} (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    O.score l x ≤ 2*(O.score l (x*y)+O.score l y) := by
  have a := in_power O.unit hx O.pos
  have b := in_power O.unit hy O.pos
  have t : O.q x ^ 2 ≤ 2*(O.q (x*y)^2+O.q y^2) := O.motion.diff_sq a b
  have e := (O.both _ (O.M_sym l) (O.valid_M hl)).diff_sq a b
  rw [O.both_sq,O.both_sq,O.both_sq] at e
  unfold score err
  linarith only [t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg l)]

theorem score_mul (hl : l ≤ N) {x y : G} (hx : x ∈ P.dom) (hy : y ∈ P.dom) :
    O.score l (x*y) ≤ 2*(O.score l x+O.score l y) := by
  have a := in_power O.unit hx O.pos
  have b := in_power O.unit hy O.pos
  have sq {J : Type} [Fintype J] [DecidableEq J] (F : Motion P.dom J N) :
      F.q (x*y)^2 ≤ 2*(F.q x^2+F.q y^2) := by
    exact (pow_le_pow_left₀ (len_nn _) (F.subadd a b) 2).trans
      (by linarith only [sq_nonneg (F.q x-F.q y)])
  have t : O.q (x*y)^2 ≤ 2*(O.q x^2+O.q y^2) := sq O.motion
  have e := sq (O.both _ (O.M_sym l) (O.valid_M hl))
  rw [O.both_sq,O.both_sq,O.both_sq] at e
  unfold score err
  linarith only [t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg l)]

section Continuity
variable [TopologicalSpace X] {R : X → Law G} {a : X → ℝ} (p : Law.Family R)
  (F : ∀ x, Orbit (R x) ι N (a x) δ)
  (σ : G → Equiv.Perm ι) (act : ∀ x, (F x).act = σ)
  (vec : ∀ s, Continuous (fun x => (F x).b s))

include p act vec

theorem M_cont (lp : 0 < l) (i j : ι) :
    Continuous (fun x => (F x).M l i j) := by
  simp only [M,Law.cov_apply,sample,dite_eq_left lp,Law.bind,Law.uniform]
  apply continuous_const.mul
  apply continuous_finsetSum
  intro k _
  simp only [edge_avg,U,act]
  exact (p.walk k) _ fun y => p _ fun s =>
    (val_cont (shift_cont (vec s) (σ y)) i).mul (val_cont (shift_cont (vec s) (σ y)) j)

theorem score_cont (lp : 0 < l) (s : G) : Continuous (fun x => (F x).score l s) := by
  apply ((len_cont (vec s)).pow 2).add
  apply continuous_const.mul
  simp only [err,U,act,shift_diff]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((M_cont p F σ act vec lp i j).sub (M_cont p F σ act vec lp _ _)).pow 2

end Continuity
end Orbit

omit [DecidableEq G] in
theorem flat_sum (s : Alphabet S) (f : G → ℝ) :
    ∑ y ∈ S, f y = (S.card:ℝ)*(Choice.flat s).law.avg f := by
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,s.unit⟩)
  change _ = _*((S.card:ℝ)⁻¹ * ∑ y ∈ S, f y)
  rw [← mul_assoc,mul_inv_cancel₀ p.ne',one_mul]

theorem square_uniform (s : Alphabet S) {K : ℕ} (size : (S^2).card ≤ K*S.card)
    (f : G → ℝ) (nn : ∀ y, 0 ≤ f y)
    (d : ∀ x ∈ S, ∀ y ∈ S, f x ≤ 2*(f (x*y)+f y))
    {x : G} (hx : x ∈ S) : f x ≤ 4*K*(Choice.flat (s.power 2)).law.avg f := by
  have p : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,s.unit⟩)
  have a : ∑ y ∈ S, f (x*y) ≤ ∑ y ∈ S^2, f y := by
    have h : Set.InjOn (fun z => x*z) ↑S := fun _ _ _ _ e => mul_left_cancel e
    rw [← sum_image h]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      rw [sq]
      exact mul_mem_mul hx hy
    exact fun _ _ _ => nn _
  have b : ∑ y ∈ S, f y ≤ ∑ y ∈ S^2, f y :=
    sum_le_sum_of_subset_of_nonneg (fun _ hy => in_power s.unit hy (by decide)) fun _ _ _ => nn _
  have t := sum_le_sum (s := S) (fun y hy => d x hx y hy)
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib] at t
  have q : ∑ y ∈ S^2, f y ≤ (K:ℝ)*S.card*(Choice.flat (s.power 2)).law.avg f := by
    rw [flat_sum (s.power 2)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (Law.ge _ fun _ _ => nn _)
  apply le_of_mul_le_mul_left _ p
  linarith only [t,a,b,q]

namespace Orbit
variable (O : Orbit P ι N A δ)

theorem score_uniform (hl : l ≤ N) (s : Alphabet S) (sub : S ⊆ P.dom)
    {K : ℕ} (size : (S^2).card ≤ K*S.card)
    {z : G} (hz : z ∈ S^2) :
    O.score l z ≤ 16*K*(Choice.flat (s.power 2)).law.avg (O.score l) := by
  have t {x} (hx : x ∈ S) := square_uniform s size (O.score l) (O.score_nn l)
    (fun _ hx _ hy => O.score_diff hl (sub hx) (sub hy)) hx
  rw [sq] at hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  linarith only [O.score_mul hl (sub hx) (sub hy),t hx,t hy]

end Orbit
end BGT.Walks
