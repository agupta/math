module
public import GrowthGap.SignalNoise

/-! A variational information bound with independent noise.
Capping only the upper tail leaves a global quadratic majorant for the
exponential test. The variance cost may depend on the observation. -/

@[expose] public noncomputable section
namespace BGT.Walks.Law
open Finset
open scoped Pointwise

variable {X G : Type} [Group G] [DecidableEq G] [DecidableEq X]
  (W : Law X) (Y : Law G) (d : X → G)

def observed : Law G := (W.push d).times Y

omit [DecidableEq X] in
theorem observed_avg (f : G → ℝ) :
    (W.observed Y d).avg f = W.avg fun x => Y.avg fun y => f (d x*y) := rfl

omit [DecidableEq X] in
theorem observed_mem {x : X} (hx : x ∈ W.dom) {y : G} (hy : y ∈ Y.dom) :
    d x*y ∈ (W.observed Y d).dom :=
  mul_mem_mul (mem_biUnion.mpr ⟨x,hx,mem_singleton_self _⟩) hy

omit [DecidableEq X] in
theorem tilt_observed {x : X} (hx : x ∈ W.dom) (F : X → G → ℝ) :
    let Q := W.observed Y d
    Y.avg (fun y => Real.exp (F x (d x*y)) * Q.prob (d x*y) / Y.prob y) ≤
    Q.avg (fun z => Real.exp (F x z)) := by
  let Q := W.observed Y d
  dsimp only
  rw [Y.expand,Q.expand]
  calc
    _ = ∑ z ∈ Y.dom.image (d x * ·), Q.prob z * Real.exp (F x z) := by
      rw [sum_image (fun _ _ _ _ h => mul_left_cancel h)]
      apply sum_congr rfl
      intro y hy
      have py := Y.prob_pos hy
      change Y.prob y * (Real.exp _ * Q.prob _ / Y.prob y) = _
      field_simp
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact W.observed_mem Y d hx hy
      exact fun z _ _ => mul_nonneg (Q.prob_nonneg z) (Real.exp_pos _).le

theorem information_observed (F : X → G → ℝ) (c : G → ℝ)
    (test : ∀ z, W.avg (fun x => Real.exp (F x z)) ≤ Real.exp (c z)) :
    W.avg (fun x => Y.avg (fun y => F x (d x*y))) ≤
      (W.observed Y d).avg c + (W.observed Y d).entropy - Y.entropy := by
  let Q := W.observed Y d
  let f := fun x z => F x z - c z
  let T := fun x y => Real.exp (f x (d x*y)) * Q.prob (d x*y) / Y.prob y
  have mass : W.avg (fun x => Y.avg (T x)) ≤ 1 := by
    refine (W.mono (g := fun x => Q.avg (fun z => Real.exp (f x z)))
      fun _ hx => W.tilt_observed Y d hx f).trans ?_
    rw [W.interchange Q (fun x z => Real.exp (f x z))]
    apply Q.le
    intro z _
    simp only [f,Real.exp_sub,Law.div]
    exact (div_le_one (Real.exp_pos _)).mpr (test z)
  let neg := fun (p : Law G) (x : G) => - Real.log (p.prob x)
  have bd : W.avg (fun x => Y.avg (fun y =>
      F x (d x*y) - c (d x*y) + neg Y y - neg Q (d x*y) + 1)) ≤ 1 := by
    apply le_trans _ mass
    apply W.mono
    intro x hx
    apply Y.mono
    intro y hy
    have py := Y.prob_pos hy
    have pz : 0 < Q.prob (d x*y) := Q.prob_pos (W.observed_mem Y d hx hy)
    refine (Real.add_one_le_exp _).trans_eq ?_
    unfold neg T f
    rw [show F x (d x*y) - c (d x*y) + -Real.log (Y.prob y) - -Real.log (Q.prob (d x*y)) =
      (F x (d x*y) - c (d x*y)) + Real.log (Q.prob (d x*y)) - Real.log (Y.prob y) by ring,
      Real.exp_sub,Real.exp_add,Real.exp_log py,Real.exp_log pz]
  simp only [Y.add,Y.sub,Y.const,W.add,W.sub,W.const] at bd
  change _ ≤ (W.avg fun x => Y.avg fun y => c (d x*y)) +
    (W.avg fun x => Y.avg fun y => neg Q (d x*y)) - Y.avg (neg Y)
  linarith only [bd]

theorem exp_cap (t : ℝ) : Real.exp (min t 1) ≤ 1+t+t^2 := by
  by_cases a : -1 ≤ t
  · have v : |min t 1| ≤ 1 := _root_.abs_le.mpr ⟨le_min a (by norm_num),min_le_right _ _⟩
    have p := (_root_.abs_le.mp (Real.abs_exp_sub_one_sub_id_le v)).2
    rcases le_total t 1 with h|h
    · rw [min_eq_left h] at p ⊢
      linarith
    rw [min_eq_right h] at p ⊢
    nlinarith
  rw [min_eq_left (by linarith : t ≤ 1)]
  exact (Real.exp_le_one_iff.mpr (by linarith : t ≤ 0)).trans
    (by nlinarith only [le_of_not_ge a])

omit [DecidableEq X] in
theorem cap_test (f : X → ℝ) (z : W.avg f = 0) {b : ℝ} (sq : W.avg (fun x => f x ^ 2) ≤ b) :
    W.avg (fun x => Real.exp (min (f x) 1)) ≤ Real.exp b := by
  have t := W.mono fun x _ => exp_cap (f x)
  rw [W.add,W.add,W.const,z] at t
  linarith only [t,sq,Real.add_one_le_exp b]

theorem cap_tail {p q t : ℝ} (h : t ≤ p+q) : t - 2*p^2 - 8*q^4 ≤ min t 1 := by
  apply le_min (by linarith only [sq_nonneg p,sq_nonneg (q^2)])
  have a : p-2*p^2 ≤ 1/2 := by nlinarith [sq_nonneg (2*p-1)]
  have b : q-8*q^4 ≤ 1/2 := by
    by_cases c : q ≤ 1/2
    · linarith only [c,sq_nonneg (q^2)]
    have d : 1/2 ≤ q := (le_of_not_ge c)
    have e : 1/8 ≤ q^3 := by
      exact (show (1:ℝ)/8 = (1/2:ℝ)^3 by norm_num).le.trans ( pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) d 3)
    linarith only [mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ q)]
  linarith only [a,b,h]

end BGT.Walks.Law
