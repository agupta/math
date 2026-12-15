module
public import GrowthGap.StagePacking

/-! Stop a walk on the first ambient step, with a deterministic cap.
The same construction on a product group couples two copies, using a
common stopping time and a common ambient step. -/

@[expose] public noncomputable section
namespace BGT.Walks.Law
open Finset
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] (R Q : Law G) (i : ℕ) {n : ℕ}

def halt : ℕ → Law G
  | 0 => point 1
  | k+1 => (R.times (halt k)).blend Q i

theorem halt_zero (f : G → ℝ) : (R.halt Q i 0).avg f = f 1 := rfl

theorem halt_step (n : ℕ) (f : G → ℝ) :
    (speed i^2+1)*(R.halt Q i (n+1)).avg f =
      speed i^2*(R.halt Q i n).avg (fun y => R.avg fun x => f (x*y)) + Q.avg f := by
  rw [halt,blend_times,times_avg,R.swap _ (fun x y => f (x*y))]

theorem halt_mem {S : Finset G} (unit : 1 ∈ S) (r : R.dom ⊆ S) (q : Q.dom ⊆ S) :
    (R.halt Q i n).dom ⊆ S^n := by
  induction n with
  | zero => exact Subset.refl _
  | succ n ih =>
    intro x hx
    rw [halt,blend,mix_dom] at hx
    rcases mem_union.mp hx with a|a
    · obtain ⟨x,hs,y,hy,rfl⟩ := mem_mul.mp a
      rw [pow_succ']
      exact mul_mem_mul (r hs) (ih hy)
    exact in_power unit (q a) (Nat.succ_pos _)

theorem halt_le (f : G → ℝ) {c : ℝ} (endpt : (R.walk n).avg f ≤ c)
    (tail : ∀ j < n, ((R.walk j).times Q).avg f ≤ c) :
    (R.halt Q i n).avg f ≤ c := by
  induction n generalizing f with
  | zero => exact endpt
  | succ n ih =>
    let g (y : G) := R.avg fun x => f (x*y)
    have a : (R.walk n).avg g ≤ c := by
      rw [R.walk_succ,R.swap _ (fun x y => f (x*y))] at endpt
      exact endpt
    have b : ∀ j < n, ((R.walk j).times Q).avg g ≤ c := by
      intro j hj
      have t := tail (j+1) (by omega)
      rw [times_avg,R.walk_succ] at t
      simp only [mul_assoc] at t
      unfold g
      rw [← R.swap ((R.walk j).times Q) (fun x y => f (x*y))]
      exact t
    have t : Q.avg f ≤ c := by simpa only [times_avg,walk_zero,one_mul] using tail 0 (by omega)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < speed i^2+1)
    rw [halt_step,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih g a b) (sq_nonneg _)) t

theorem halt_lower (f : G → ℝ) (nn : ∀ x, 0 ≤ f x) :
    (1-(n:ℝ)/(speed i^2+1))*(R.walk n).avg f ≤ (R.halt Q i n).avg f := by
  induction n generalizing f with
  | zero => simp [halt_zero]
  | succ n ih =>
    let g (y : G) := R.avg fun x => f (x*y)
    have h := ih g (fun _ => R.avg_nn fun _ _ => nn _)
    have a : (R.walk n).avg g = (R.walk (n+1)).avg f := by
      rw [R.walk_succ,R.swap _ (fun x y => f (x*y))]
    rw [a] at h
    have p : 0 < speed i^2+1 := by positivity
    apply le_of_mul_le_mul_left _ p
    rw [halt_step,Nat.cast_succ,← mul_assoc]
    have b : (speed i^2+1)*(1-((n:ℝ)+1)/(speed i^2+1)) =
        speed i^2*(1-(n:ℝ)/(speed i^2+1)) - (n:ℝ)/(speed i^2+1) := by
      field_simp
      ring
    rw [b,sub_mul,mul_assoc]
    exact (sub_le_self _ (mul_nonneg (by positivity) ((R.walk _).avg_nn fun _ _ => nn _))).trans
      ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
        (le_add_of_nonneg_right (Q.avg_nn fun _ _ => nn _)))

theorem halt_half (f : G → ℝ) (nn : ∀ x, 0 ≤ f x)
    (small : 2*(n:ℝ) ≤ speed i^2+1) :
    (R.walk n).avg f / 2 ≤ (R.halt Q i n).avg f := by
  have b : (n:ℝ)/(speed i^2+1) ≤ 1/2 :=
    (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  apply le_trans _ (R.halt_lower Q i f nn)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) ((R.walk _).avg_nn fun _ _ => nn _)

def independent : Law (G × G) := R.bind (fun x => R.push (x,·))
def diagonal : Law (G × G) := R.push (fun x => (x,x))
def couple (n : ℕ) := R.independent.halt Q.diagonal i n

omit [Group G] in
theorem independent_avg (f : G × G → ℝ) :
    R.independent.avg f = R.avg fun x => R.avg fun y => f (x,y) := rfl

omit [Group G] in
theorem diagonal_avg (f : G × G → ℝ) : R.diagonal.avg f = R.avg fun x => f (x,x) := rfl

theorem independent_walk (n : ℕ) (f : G × G → ℝ) :
    (R.independent.walk n).avg f = (R.walk n).avg fun x => (R.walk n).avg fun y => f (x,y) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [walk_succ,independent_avg,ih,Prod.mk_mul_mk]
    exact R.congr fun s _ => R.swap _ (fun t x => (R.walk n).avg fun y => f (s*x,t*y))

theorem couple_left (n : ℕ) (f : G → ℝ) :
    (R.couple Q i n).avg (fun p => f p.1) = (R.halt Q i n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold couple at *
    rw [halt,halt,blend,mix_avg,blend,mix_avg,times_avg,times_avg,independent_avg,diagonal_avg]
    have e (x : G) := ih (fun y => f (x*y))
    simp only [Prod.fst_mul,e,Law.const]

theorem couple_right (n : ℕ) (f : G → ℝ) :
    (R.couple Q i n).avg (fun p => f p.2) = (R.halt Q i n).avg f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold couple at *
    rw [halt,halt,blend,mix_avg,blend,mix_avg,times_avg,times_avg,independent_avg,diagonal_avg]
    have e (x : G) := ih (fun y => f (x*y))
    simp only [Prod.snd_mul,e,Law.const]

theorem couple_upper (f : G × G → ℝ) {c : ℝ}
    (b : ∀ j ≤ n, ∀ t ∈ Q.dom, (R.walk j).avg
      (fun x => (R.walk j).avg fun y => f (x*t,y*t)) ≤ c) (unit : 1 ∈ Q.dom) :
    (R.couple Q i n).avg f ≤ c := by
  apply R.independent.halt_le
  · rw [independent_walk]
    simpa only [mul_one] using b n le_rfl _ unit
  intro j hj
  rw [times_avg,R.independent_walk]
  change (R.walk j).avg (fun x => (R.walk j).avg
    fun y => Q.avg fun t => f (x*t,y*t)) ≤ c
  simp_rw [(R.walk j).swap Q (fun y t => f (_*t,y*t))]
  rw [(R.walk j).swap Q (fun x t => (R.walk j).avg fun y => f (x*t,y*t))]
  exact Q.le (b _ hj.le)

end BGT.Walks.Law
