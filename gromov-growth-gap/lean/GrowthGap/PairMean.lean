module
public import GrowthGap.PairLaw

/-! Marginal displacement of a stopped pair. Stopping at the first
ambient letter preserves the small drift of the mixed walk. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Law
open scoped Pointwise

variable {G ι X : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {R Q : Law G} {S : Finset G} {N n i : ℕ} {A δ : ℝ}

namespace Law

omit [Group G] in
theorem support_of_avg {P : Law X} {Q : Law G} (p : X → G)
    (eq : ∀ f : G → ℝ, P.avg (fun x => f (p x)) = Q.avg f) {x : X} (hx : x ∈ P.dom) :
    p x ∈ Q.dom := by
  by_contra no
  let f (z : G) : ℝ := if z = p x then 1 else 0
  have t : 0 < P.avg (fun y => f (p y)) :=
    P.strict (fun _ _ => by unfold f; split <;> norm_num) ⟨_,hx,by simp [f]⟩
  rw [eq] at t
  exact t.not_ge (Q.le fun z hz => by
    have ne : z ≠ p x := fun e => no (e ▸ hz)
    simp [f,ne])

theorem couple_mem {x : G × G} (hx : x ∈ (R.couple Q i n).dom) :
    x.1 ∈ (R.halt Q i n).dom ∧ x.2 ∈ (R.halt Q i n).dom :=
  ⟨support_of_avg Prod.fst (R.couple_left Q i n) hx,
    support_of_avg Prod.snd (R.couple_right Q i n) hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem left_mean (R Q : Law G) (i n : ℕ) (f : G → ι → ℝ) :
    (R.couple Q i n).meanVec (fun p => f p.1) = (R.halt Q i n).meanVec f :=
  funext fun j => R.couple_left Q i n (fun x => f x j)

omit [Fintype ι] [DecidableEq ι] in
theorem right_mean (R Q : Law G) (i n : ℕ) (f : G → ι → ℝ) :
    (R.couple Q i n).meanVec (fun p => f p.2) = (R.halt Q i n).meanVec f :=
  funext fun j => R.couple_right Q i n (fun x => f x j)

end Law

namespace Motion
variable (F : Motion S ι N)

theorem mean_walk (sub : R.dom ⊆ S) (hn : n ≤ N) :
    len ((R.walk n).meanVec F.b) ≤ (n:ℝ)*len (R.meanVec F.b) := by
  induction n with
  | zero =>
    rw [show (R.walk 0).meanVec F.b = F.b 1 from rfl,F.zero,len_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have e : (R.walk (n+1)).meanVec F.b = (R.walk n).meanVec F.b +
        (R.walk n).meanVec (fun x => R.meanVec (fun s => F.U x *ᵥ F.b s)) := by
      rw [← Law.mean_add]
      have a : (R.walk (n+1)).meanVec F.b =
          (R.walk n).meanVec (fun x => R.meanVec (fun s => F.b (x*s))) :=
        funext fun j => R.walk_last n (fun x => F.b x j)
      rw [a]
      apply Law.mean_congr
      intro x hx
      rw [R.walk_dom] at hx
      rw [← R.mean_const (F.b x),← R.mean_add]
      exact R.mean_congr fun _ hs => F.add
        (pow_subset_pow_right F.unit (by omega : n ≤ N) (pow_subset_pow_left sub hx))
        (in_power F.unit (sub hs) F.pos)
    rw [e,Nat.cast_succ,add_mul,one_mul]
    exact (len_add _ _).trans (add_le_add (ih (by omega))
      (Law.len_mean_le _ fun x _ => by rw [R.mean_mulVec,F.isometry]))

end Motion

namespace Orbit
variable (O : Orbit (R.blend Q i) ι N A δ)

theorem halted_mean (hn : n ≤ N) :
    len ((R.halt Q i n).meanVec O.b) ≤ n*δ := by
  induction n with
  | zero =>
    rw [show (R.halt Q i 0).meanVec O.b = O.b 1 from rfl,O.zero,len_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let T := R.halt Q i n
    let V := R.meanVec (fun x => O.U x *ᵥ T.meanVec O.b)
    have nat : 0 ≤ (n:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) O.dp
    have v : len V ≤ (n:ℝ)*δ := R.len_mean_le fun x _ => by
      rw [O.isometry]; exact ih (by omega)
    have sub : T.dom ⊆ (R.blend Q i).dom^n :=
      R.halt_mem Q i O.unit subset_union_left subset_union_right
    have m : (R.times T).meanVec O.b = R.meanVec O.b + V := by
      unfold V
      rw [← R.mean_add]
      change R.meanVec (fun x => T.meanVec (fun s => O.b (x*s))) = _
      apply R.mean_congr
      intro x hx
      rw [← T.mean_mulVec,← T.mean_const (O.b x),← T.mean_add]
      exact T.mean_congr fun _ hs => O.add (O.base (mem_union_left _ hx)) (O.pad (sub hs) (by omega))
    have step : (speed i^2+1) • (R.halt Q i (n+1)).meanVec O.b =
        (speed i^2+1) • (R.blend Q i).meanVec O.b + speed i^2 • V := by
      funext j
      have e := congrFun m j
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,meanVec,halt,blend_times] at e ⊢
      change speed i^2 * (R.times T).avg (fun x => O.b x j) + _ = _
      rw [e]
      ring
    have p : 0 < speed i^2+1 := by positivity
    apply le_of_mul_le_mul_left _ p
    rw [← len_scale _ p.le,step,Nat.cast_succ]
    apply (len_add _ _).trans
    rw [len_scale _ p.le,len_scale _ (sq_nonneg _)]
    linarith only [mul_le_mul_of_nonneg_left O.drift p.le,
      mul_le_mul_of_nonneg_left v (sq_nonneg (speed i)),nat]

theorem active_drift (tiny : speed i * δ ≤ 1) : len (R.meanVec O.b) ≤ 4/speed i := by
  have a := speed_ge i
  have p := speed_pos i
  have t : len (Q.meanVec O.b) ≤ 2*speed i := by
    apply le_of_sq_le_sq _ (by positivity)
    apply (Q.mean_len_sq _).trans
    have b := R.blend_right Q i (fun s => sq_nonneg (len (O.b s)))
    rw [O.energy] at b
    linarith only [b,sq_nonneg (speed i)]
  have step : speed i ^ 2 • R.meanVec O.b =
      (speed i^2+1) • (R.blend Q i).meanVec O.b - Q.meanVec O.b := by
    funext j
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,meanVec,blend_times,add_sub_cancel_right]
  have e := len_sub ((speed i^2+1) • (R.blend Q i).meanVec O.b) (Q.meanVec O.b)
  rw [← step,len_scale _ (sq_nonneg _),len_scale _ (by positivity)] at e
  apply (le_div_iff₀ p).mpr
  apply le_of_mul_le_mul_left _ p
  linarith only [e,t,mul_le_mul_of_nonneg_left O.drift
    (by positivity : 0 ≤ speed i^2+1),mul_le_mul_of_nonneg_left tiny p.le,
    mul_le_mul_of_nonneg_right (one_le_pow₀ a (n := 2)) O.dp]

end Orbit
end BGT.Walks
