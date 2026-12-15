module
public import GrowthGap.PairProjected

/-! Project the forward and reverse martingale decomposition. This is
a first moment estimate. In particular we only need the second moment
of the product factors arising from the failure to commute. -/

@[expose] public noncomputable section
namespace BGT.Walks.Motion
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S : Finset G} {R : Law G} {N n : ℕ} {L B η : ℝ}
  (F : Motion S ι N) (Q : Matrix ι ι ℝ) (e : G → ℝ)
  (move : ∀ x v, len (Q *ᵥ F.U x *ᵥ v) ≤ len (Q *ᵥ v)+e x*len v)

include move

theorem projected_rev (sub : R.dom ⊆ S) (hn : 2*n ≤ N)
    {w : List G} (hw : w ∈ (R.words n).dom) :
    let m := R.meanVec F.b
    let Z := F.sum (F.centered R)
    2*len (Q *ᵥ F.b w.prod) ≤ len (Q *ᵥ Z w)+len (Q *ᵥ Z (flipWord w))+
      e w.prod*len (Z (flipWord w)) + 2*len (Q *ᵥ m) + e w.prod*len m := by
  let m := R.meanVec F.b
  let Z := F.sum (F.centered R)
  have a := congrArg (Q *ᵥ ·) (F.rev_path sub hn hw)
  dsimp only at a ⊢
  rw [mulVec_add,mulVec_add,mulVec_sub,mulVec_sub,← two_smul ℝ] at a
  rw [← len_scale _ (by norm_num : (0:ℝ) ≤ 2),a]
  apply (len_add _ _).trans
  apply (add_le_add (len_sub _ _) (len_sub _ _)).trans
  linarith only [move w.prod (Z (flipWord w)),move w.prod m]

set_option maxHeartbeats 600000 in
theorem projected_walk (sub : R.dom ⊆ S) (sym : R.Symm) (hn : 2*n ≤ N)
    (l : 1 ≤ L) (big : 1 ≤ B) (p : 0 < η) (sizeN : (n:ℝ) ≤ L^2)
    (first : R.avg (fun s => len (Q *ᵥ F.b s)^2) ≤ η^2)
    (size : R.avg (fun s => F.q s^2) ≤ B^2)
    (err : ∀ i ≤ n, (R.walk i).avg (fun x => e x^2) ≤ 4*L^2*η^2) :
    (R.walk n).avg (fun x => len (Q *ᵥ F.b x)) ≤ 10*L^2*η*B := by
  let m := R.meanVec F.b
  let Z := F.sum (F.centered R)
  let W := R.words n
  have lp : 0 < L := by linarith
  have bp : 0 < B := by linarith
  have mean : len m ≤ B := le_of_sq_le_sq ((R.mean_len_sq _).trans size) bp.le
  have center : len (Q *ᵥ m) ≤ η := by
    unfold m
    rw [← R.mean_mulVec]
    exact le_of_sq_le_sq ((R.mean_len_sq _).trans first) p.le
  have zm : W.avg (fun w => len (Q *ᵥ Z w)) ≤ 4*L^2*η*B := by
    apply le_of_sq_le_sq _ (by positivity)
    exact (W.sq_le _).trans (F.projected_sum Q e move first size err l big sizeN)
  have f : W.avg (fun w => e w.prod^2) ≤ (2*L*η)^2 := by
    unfold W
    rw [R.words_prod n (fun x => e x^2)]
    exact (err _ le_rfl).trans_eq (by ring)
  have g : W.avg (fun w => len (Z (flipWord w))^2) ≤ (L*B)^2 := by
    unfold W Z
    rw [R.words_flip sym n (fun w => len (F.sum (F.centered R) w)^2),
      F.sum_second (F.center_zero R),mul_pow]
    exact mul_le_mul sizeN ((F.center_second R).trans size)
      (R.avg_nn fun _ _ => sq_nonneg _) (sq_nonneg _)
  have cost : W.avg (fun w => e w.prod * len (Z (flipWord w))) ≤ (2*L*η)*(L*B) :=
    W.product_estimate (by positivity) (by positivity) f g
  have avg : W.avg (fun w => e w.prod) ≤ 2*L*η :=
    le_of_sq_le_sq ((W.sq_le _).trans f) (by positivity)
  have am := mul_le_mul avg mean (len_nn _) (by positivity : 0 ≤ 2*L*η)
  have z : η ≤ L^2*η*B := (le_mul_of_one_le_left p.le (one_le_pow₀ l)).trans
    (le_mul_of_one_le_right (by positivity) big)
  have t := mul_le_mul_of_nonneg_right (le_self_pow₀ l (by decide : 2 ≠ 0))
    (mul_pos p bp).le
  have a := W.mono fun _ hw => F.projected_rev Q e move sub hn hw
  change W.avg (fun w => 2*len (Q *ᵥ F.b w.prod)) ≤
    W.avg (fun w => len (Q *ᵥ Z w)+len (Q *ᵥ Z (flipWord w)) +
      e w.prod*len (Z (flipWord w)) + 2*len (Q *ᵥ m) + e w.prod*len m) at a
  rw [Law.mul,Law.add,Law.add,Law.add,Law.add,Law.const,Law.rmul,
    R.words_prod n (fun x => len (Q *ᵥ F.b x)),R.words_flip sym n (fun w => len (Q *ᵥ Z w))] at a
  linarith only [a,cost,zm,center,am,z,t,p]

end BGT.Walks.Motion
