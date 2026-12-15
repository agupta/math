module
public import GrowthGap.MixedValue

/-! A dyadic increase in regularized value forces an active energy share.
The comparison is simultaneous over all the reweightings used later. -/

@[expose] public noncomputable section
namespace BGT.Walks.Trial
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q : Law G} {r m n i : ℕ} {T : Finset G} {τ ρ α : ℝ} {W : Window P ι r}
  (L : Trial W Q T m n τ ρ)

theorem value_top : ∃ A : Choice T, 1/16 ≤ L.value m A := by
  by_contra! h
  let t := L.alpha
  let : Nonempty ↥T := ⟨⟨1,t.unit⟩⟩
  let A := Choice.varied t (Choice.flat t)
  let f := fun x => L.state m (A x)
  let z := Real.sqrt τ * speed m
  have sp : 0 < z := mul_pos (Real.sqrt_pos.mpr L.tau) (speed_pos m)
  let score := fun x (j : ↥T) => z^2*len (W.jump (f x) j.val)^2
  have ct (j : ↥T) : Continuous (fun x => score x j) :=
    continuous_const.mul ((len_cont (W.toMoves.jump_cont
      (L.state_cont m (Choice.varied_family t (Choice.flat t))) j.val)).pow 2)
  have b (x) : len (f x - L.v)^2 + z^2*charge W (A x).law (f x) < 1/16 := by
    have d := (L.pay_low m (A x) (f x)).trans_lt (h (A x))
    rw [show z^2 = τ * speed m^2 by unfold z; rw [mul_pow,Real.sq_sqrt L.tau.le]]
    linarith only [d,L.rp]
  have avg (x) : (Cube.vote x).avg (score x) ≤ 1 := by
    have c := Choice.varied_vote t (Choice.flat t) x
      (fun s => len (W.jump (f x) s)^2) (fun _ => sq_nonneg _)
    change _ ≤ 8*charge W (A x).law (f x) at c
    unfold score
    rw [Law.mul]
    linarith only [b x,sq_nonneg (len (f x-L.v)),
      mul_le_mul_of_nonneg_left c (sq_nonneg z)]
  obtain ⟨x,bd⟩ := Cube.balance score ct (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    one_pos avg
  have close : len (f x-L.v) ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [b x,mul_nonneg (sq_nonneg z) (charge_nn W (A x).law (f x))]
  have jump : ∀ s ∈ T, len (W.jump (f x) s) ≤ 2/z := by
    intro s hs
    rw [le_div_iff₀ sp,mul_comm]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    exact (bd ⟨s,hs⟩).trans (by norm_num)
  obtain ⟨j,sj,jr,y,hy,out⟩ := L.far
  change 100*(j:ℝ) ≤ z at sj
  have cut := W.word_bound jr (L.support_state m (A x))
    (show T ⊆ P.dom by rw [L.dom]; exact subset_union_left) jump hy
  have p : (j:ℝ)*(2/z) ≤ 1/50 := by
    rw [← mul_div_assoc,div_le_div_iff₀ sp (by norm_num)]
    linarith
  linarith only [W.jump_approx y L.v (f x),cut,close,p,out]

/-- No maximizer over the space of laws is needed. -/
theorem select (ap : 0 < α) (slow : (1+α)^m * (3*ρ) < 1/16) :
    ∃ i < m, ∃ A : Choice T, ∀ B : Choice T, (1+α)*L.value i B < L.value (i+1) A := by
  by_contra! h
  have bound (i : ℕ) (hi : i ≤ m) (A : Choice T) : L.value i A ≤ (1+α)^i*(3*ρ) := by
    induction i generalizing A with
    | zero => rw [pow_zero,one_mul]; exact L.value_base A
    | succ i ih =>
      obtain ⟨B,hB⟩ := h i (by omega) A
      rw [pow_succ',mul_assoc]
      exact hB.trans (mul_le_mul_of_nonneg_left (ih (by omega) B) (by positivity))
  obtain ⟨A,p⟩ := L.value_top
  exact slow.not_ge (p.trans (bound m (le_refl _) A))

theorem active (ap : 0 < α) (rp : 2*ρ ≤ α) (hi : i < m)
    {A : Choice T} (opt : ∀ B, (1+α)*L.value i B < L.value (i+1) A) (x : Cube.Box ↥T) :
    let B := Choice.varied L.alpha A x
    α*L.value i B ≤ 32*τ*speed i^2*charge W B.law (L.state i B) := by
  intro B
  let f := L.state i B
  have diff : α*L.value i B ≤ 16*τ*speed i^2*charge W B.law f + ρ^2 := by
    have d := (opt B).trans_le (L.compare (i+1) A hi f)
    have p : L.value i B = len (f-L.v)^2 + τ*(speed i^2*charge W B.law f+charge W Q f) + ρ :=
      L.pay_eq _ _ _
    have c : charge W A.law f ≤ 4*charge W B.law f :=
      Choice.varied_keep L.alpha A x _ (fun _ => sq_nonneg _)
    rw [L.pay_eq,speed_succ] at d
    linarith only [d,p,mul_le_mul_of_nonneg_left c (mul_nonneg L.tau.le (sq_nonneg (speed i))),
      mul_nonneg (mul_nonneg L.tau.le (sq_nonneg (speed i))) (charge_nn W B.law f)]
  have err := (mul_le_mul_of_nonneg_right rp L.rp.le).trans
    (mul_le_mul_of_nonneg_left (L.floor i B) ap.le)
  change _ ≤ 32*τ*speed i^2*charge W B.law f
  linarith only [diff,err]

end BGT.Walks.Trial
