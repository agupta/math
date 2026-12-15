module
public import GrowthGap.MixedTrial

/-! Regularized values and one-sided comparison across the dyadic scales. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q : Law G} {r m n : ℕ} {T : Finset G} {τ ρ : ℝ} {W : Window P ι r}

namespace Law

def blend (R Q : Law G) (i : ℕ) : Law G := R.mix Q (speed i^2) (pow_pos (speed_pos i) _)

omit [Group G] in
theorem blend_times (R Q : Law G) (i : ℕ) (f : G → ℝ) :
    (speed i^2+1)*(R.blend Q i).avg f = speed i^2*R.avg f + Q.avg f :=
  R.mix_times Q _ f

theorem blend_symm {R Q : Law G} (p : R.Symm) (q : Q.Symm) (i : ℕ) :
    (R.blend Q i).Symm := mix_symm _ _ p q _

omit [Group G] in
theorem Family.blend {X : Type} [TopologicalSpace X] {R : X → Law G} (p : Family R)
    (Q : Law G) (i : ℕ) : Family fun x => (R x).blend Q i :=
  p.mix (family_const Q) _

omit [Group G] in
theorem blend_left (R Q : Law G) (i : ℕ) {f : G → ℝ} (nn : ∀ s, 0 ≤ f s) :
    R.avg f ≤ 2*(R.blend Q i).avg f := by
  have t := R.blend_times Q i f
  have q := Q.ge (f := f) fun _ _ => nn _
  have b := (R.blend Q i).ge (f := f) fun _ _ => nn _
  have p := one_le_pow₀ (speed_ge i) (n := 2)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le p)
  linarith only [t,q,mul_le_mul_of_nonneg_right p b]

omit [Group G] in
theorem blend_right (R Q : Law G) (i : ℕ) {f : G → ℝ} (nn : ∀ s, 0 ≤ f s) :
    Q.avg f ≤ 2*speed i^2*(R.blend Q i).avg f := by
  have t := R.blend_times Q i f
  have q := R.ge (f := f) fun _ _ => nn _
  have b := (R.blend Q i).ge (f := f) fun _ _ => nn _
  have p := one_le_pow₀ (speed_ge i) (n := 2)
  linarith only [t,mul_le_mul_of_nonneg_right p b,mul_nonneg (sq_nonneg (speed i)) q]

end Law

def cost (τ : ℝ) (i : ℕ) := τ*(speed i^2 + 1)

namespace Trial
variable (L : Trial W Q T m n τ ρ) (i : ℕ) (A : Choice T)

def state := (W.toMoves.withLaw (A.law.blend Q i)).solve L.v (cost τ i) n

def pay (f : ι → ℝ) :=
  (W.toMoves.withLaw (A.law.blend Q i)).objective L.v (cost τ i) f + ρ

def value := L.pay i A (L.state i A)

def charge (W : Window P ι r) (R : Law G) (f : ι → ℝ) :=
  R.avg fun s => len (W.jump f s)^2

theorem charge_nn (W : Window P ι r) (R : Law G) (f : ι → ℝ) :
    0 ≤ charge W R f := R.ge fun _ _ => sq_nonneg _

theorem pay_eq (f : ι → ℝ) :
    L.pay i A f = len (f-L.v)^2 + τ*(speed i^2*charge W A.law f+charge W Q f) + ρ := by
  rw [pay,Moves.objective,cost,mul_assoc]
  exact congrArg (fun t => len (f-L.v)^2 + τ*t + ρ)
    (A.law.blend_times Q i (fun s => len (W.jump f s)^2))

theorem state_cont {X : Type} [TopologicalSpace X] {B : X → Choice T}
    (c : Law.Family fun x => (B x).law) :
    Continuous (fun x => L.state i (B x)) :=
  W.toMoves.solve_cont (c.blend Q i) _ _ _

include L

theorem tau : 0 < τ := zero_lt_one.trans_le L.tp
theorem cp : 0 < cost τ i := mul_pos L.tau (by positivity)

theorem support_law : (A.law.blend Q i).dom = P.dom := by
  rw [Law.blend,Law.mix_dom,A.dom,← L.dom]

theorem support_state : W.Supported r (L.state i A) :=
  W.solve_on L.support (L.support_law i A) _ (by have := L.room; omega)

theorem residual (hi : i ≤ m) :
    len ((W.toMoves.withLaw (A.law.blend Q i)).gradient L.v (cost τ i) (L.state i A)) ≤ ρ := by
  apply Moves.residual_small _ _ (L.cp i) L.unit L.rp
  exact le_trans (by have := L.tau; have := speed_pos i; unfold cost; gcongr; exact speed_mono hi)
    L.budget

theorem compare (hi : i ≤ m) (g : ι → ℝ) : L.value i A ≤ L.pay i A g + ρ^2 := by
  let U := W.toMoves.withLaw (A.law.blend Q i)
  have e := U.compare L.v (L.cp i) (Law.blend_symm A.sym L.sym i) (L.state i A) g
    (fun s hs => W.inverse (L.support_state i A) s (by rwa [← L.support_law i A]))
  have q := pow_le_pow_left₀ (len_nn _) (L.residual i A hi) 2
  change _ ≤ _ + len (U.gradient L.v (cost τ i) (L.state i A)) ^ 2 at e
  change len (U.gradient L.v (cost τ i) (L.state i A)) ^ 2 ≤ _ at q
  change U.objective L.v (cost τ i) (L.state i A) + ρ ≤ U.objective L.v (cost τ i) g + ρ + ρ^2
  linarith only [e,q]

theorem value_base : L.value 0 A ≤ 3*ρ := by
  let R := A.law.blend Q 0
  have b : 2*τ*charge W R L.v ≤ ρ := by
    rw [charge,← R.mul]
    exact R.le fun s hs => L.base s (by rwa [← L.support_law 0 A])
  have e : cost τ 0 = 2*τ := by simp [cost,speed]; ring
  have p := L.compare 0 A (Nat.zero_le m) L.v
  rw [pay,Moves.objective,sub_self,len_zero,zero_pow (by decide : 2 ≠ 0),zero_add,e] at p
  change _ ≤ 2*τ*charge W R L.v + ρ + ρ^2 at p
  nlinarith only [p,b,L.small,L.rp]

theorem pay_low (f : ι → ℝ) :
    len (f-L.v)^2 + τ*speed i^2*charge W A.law f + ρ ≤ L.pay i A f := by
  rw [L.pay_eq]
  linarith only [mul_nonneg L.tau.le (charge_nn W Q f)]

theorem floor : ρ ≤ L.value i A := by
  apply le_trans _ (L.pay_low i A (L.state i A))
  exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg L.tau.le (sq_nonneg _)) (charge_nn _ _ _)))

end Trial
end BGT.Walks
