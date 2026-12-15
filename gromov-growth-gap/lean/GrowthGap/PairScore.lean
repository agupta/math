module
public import GrowthGap.PairMean

/-! Squared displacement gain for a stopped pair. On the event with
no ambient step the two endpoints are independent. The cross term
on the entire law uses the drift of each stopped marginal. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι X : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {R Q : Law G} {N n i d : ℕ} {A δ ε : ℝ}

namespace Law

omit [DecidableEq ι] in
theorem offset (P : Law X) (f : X → ι → ℝ) (v : ι → ℝ) :
    P.avg (fun x => len (v-f x)^2) =
      P.avg (fun x => len (f x)^2) - len (P.meanVec f)^2 + len (v-P.meanVec f)^2 := by
  simp only [len_sub_sq,P.sub,P.add,P.const,P.mul,← P.dot_mean]
  ring

omit [DecidableEq ι] [DecidableEq G] in
theorem lazy_variance (lazy : R.Lazy) (f : G → ι → ℝ) (e : f 1 = 0) :
    R.avg (fun x => len (f x)^2)/2 ≤
      R.avg (fun x => len (f x)^2) - len (R.meanVec f)^2 := by
  have t := lazy (fun x => len ((2:ℝ) • R.meanVec f - f x)^2) (fun _ _ => sq_nonneg _)

  rw [R.offset,e,sub_zero,show (2:ℝ) • R.meanVec f - R.meanVec f = R.meanVec f by
    rw [two_smul,add_sub_cancel_right],len_scale _ (by norm_num)] at t
  linarith only [t]

end Law

namespace Slice
variable {P : Law G} {O : Orbit P ι N A δ} (Z : Slice O d ε)

def inc (g : G) (p : G × G) := Z.Q *ᵥ (O.U g *ᵥ O.b p.2 - O.b p.1)
def gain (g : G) (p : G × G) := len (Z.c g + Z.inc g p)^2 - Z.d g^2
def var (R : Law G) := R.avg (fun x => Z.d x^2) - len (R.meanVec Z.c)^2

theorem inc_size (g : G) (p : G × G) : len (Z.inc g p) ≤ O.q p.1 + O.q p.2 := by
  apply (Z.shrink _).trans
  exact (len_sub _ _).trans_eq (by rw [O.isometry,add_comm]; rfl)

theorem gain_le (g : G) (p : G × G) :
    Z.gain g p ≤ 2*Z.d g*(O.q p.1+O.q p.2)+(O.q p.1+O.q p.2)^2 := by
  have b := pow_le_pow_left₀ (len_nn _) ((len_add (Z.c g) (Z.inc g p)).trans
    (add_le_add le_rfl (Z.inc_size g p))) 2
  unfold gain Slice.d
  linarith only [b]

theorem coupled_energy (R Q : Law G) (g : G) (small : 2*(n:ℝ) ≤ speed i^2+1) :
    Z.var (R.walk n)/2 ≤ (R.couple Q i n).avg (fun p => len (Z.inc g p)^2) := by
  apply le_trans _ (R.independent.halt_half Q.diagonal i (fun p => len (Z.inc g p)^2)
    (fun _ => sq_nonneg _) small)
  rw [R.independent_walk,(R.walk n).swap _ (fun x y => len (Z.inc g (x,y))^2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (R.walk n).ge
  intro y _
  simp only [inc,mulVec_sub]
  change _ ≤ (R.walk n).avg (fun x => len (Z.Q *ᵥ O.U g *ᵥ O.b y - Z.c x)^2)
  rw [Law.offset (R.walk n) Z.c (Z.Q *ᵥ O.U g *ᵥ O.b y)]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem coupled_mean (R Q : Law G) (g : G) (i n : ℕ) :
    len ((R.couple Q i n).meanVec (Z.inc g)) ≤ 2*len ((R.halt Q i n).meanVec O.b) := by
  unfold inc
  rw [Law.mean_mulVec,Law.mean_sub,Law.mean_mulVec,R.right_mean,R.left_mean]
  exact (Z.shrink _).trans ((len_sub _ _).trans_eq (by rw [O.isometry,two_mul]))

theorem gain_avg (W : Law (G × G)) (g : G) :
    W.avg (Z.gain g) = W.avg (fun p => len (Z.inc g p)^2) +
      2*(Z.c g ⬝ᵥ W.meanVec (Z.inc g)) := by
  unfold gain
  simp only [len_add_sq,Slice.d,W.sub,W.const,W.add,W.mul,W.dot_mean]
  ring

theorem mean_c (R : Law G) : len (R.meanVec Z.c) ≤ len (R.meanVec O.b) := by
  unfold c
  rw [R.mean_mulVec]
  exact Z.shrink _

theorem var_lazy (lazy : R.Lazy) :
    R.avg (fun s => Z.d s ^ 2)/2 ≤ Z.var (R.walk 1) := by
  have e : (R.walk 1).meanVec Z.c = R.meanVec Z.c :=
    funext fun _ => R.walk_one _
  rw [var,R.walk_one,e]
  exact Law.lazy_variance lazy Z.c (by rw [c,O.zero,mulVec_zero])

end Slice

namespace Slice
variable {O : Orbit (R.blend Q i) ι N A δ} (Z : Slice O d ε)

theorem coupled_gain (g : G) (hn : n ≤ N) (small : 2*(n:ℝ) ≤ speed i^2+1) :
    Z.var (R.walk n)/2 - 4*n*δ*Z.d g ≤ (R.couple Q i n).avg (Z.gain g) := by
  rw [Z.gain_avg]
  have low := (abs_le.mp (dot_le (Z.c g) ((R.couple Q i n).meanVec (Z.inc g)))).1
  have b := (Z.coupled_mean R Q g i n).trans
    (mul_le_mul_of_nonneg_left (O.halted_mean hn) (by norm_num))
  unfold Slice.d
  linarith only [low,Z.coupled_energy R Q g small,mul_le_mul_of_nonneg_left b (len_nn (Z.c g))]

end Slice
end BGT.Walks
