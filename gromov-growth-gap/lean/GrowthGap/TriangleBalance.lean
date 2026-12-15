module
public import GrowthGap.TriangleTest

/-! Balancing the active weights for the triangular covariance.
Both the walk law and the law of the measured increment vary. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {X G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q R : Law G} {r m n i l : ℕ} {S T : Finset G} {τ ρ α δ A : ℝ} {W : Window P ι r}

namespace Orbit
variable (O : Orbit P ι r A δ)

def triangleScore (R : Law G) (l : ℕ) (s : G) := O.q s ^ 2 + l*O.triangleErr R l s

theorem triangleErr_nn (R : Law G) (l : ℕ) (s : G) : 0 ≤ O.triangleErr R l s := by
  unfold triangleErr mass; positivity

theorem triangleScore_q (R : Law G) (l : ℕ) (s : G) : O.q s ^ 2 ≤ O.triangleScore R l s :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (O.triangleErr_nn _ _ _))

theorem triangleScore_err (R : Law G) (l : ℕ) (s : G) : l*O.triangleErr R l s ≤
    O.triangleScore R l s := le_add_of_nonneg_left (sq_nonneg _)

theorem triangleScore_nn (R : Law G) (l : ℕ) (s : G) : 0 ≤ O.triangleScore R l s :=
  (sq_nonneg _).trans (O.triangleScore_q _ _ _)

theorem triangleScore_avg (dom : R.Dominated P) (lp : 0 < l) (hl : l ≤ 2*r) :
    P.avg (O.triangleScore R l) ≤ 3 := by
  unfold triangleScore q triangleErr
  rw [P.add,P.mul,O.energy]
  linarith only [O.triangle_comm dom lp hl]

section Continuity
variable [TopologicalSpace X] {H J : X → Law G} {a : X → ℝ} (p : Law.Family H) (q : Law.Family J)
  (F : ∀ x, Orbit (H x) ι r (a x) δ)
  (σ : G → Equiv.Perm ι) (act : ∀ x, (F x).act = σ)
  (vec : ∀ s, Continuous (fun x => (F x).b s))

include p q act vec

theorem triangle_cont (lp : 0 < l) (i j : ι) :
    Continuous (fun x => ((F x).triangle (J x) l).cov i j) := by
  have e (x) : ((F x).triangle (J x) l).cov i j =
      (∑ a ∈ range l, ∑ b ∈ range (a+1),
        ((F x).marked (J x) b).avg (fun w => w i * w j))/(2*(l:ℝ)^2) := by
    rw [eq_div_iff (by positivity),mul_comm,Law.cov_apply]
    exact (F x).triangle_avg _ _ (by simp)
  simp_rw [e]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro b _
  simp only [marked_avg,U,act]
  exact (p.walk b) _ fun y => q _ fun s =>
    (val_cont (shift_cont (vec s) (σ y)) i).mul (val_cont (shift_cont (vec s) (σ y)) j)

theorem triangleScore_cont (lp : 0 < l) (s : G) :
    Continuous (fun x => (F x).triangleScore (J x) l s) := by
  apply ((len_cont (vec s)).pow 2).add
  apply continuous_const.mul
  simp only [triangleErr,U,act,shift_diff]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((triangle_cont p q F σ act vec lp i j).sub (triangle_cont p q F σ act vec lp _ _)).pow 2

end Continuity

structure Controlled (O : Orbit (R.blend Q i) ι r A δ) (l : ℕ) (α d : ℝ) : Prop where
  lazy : R.Lazy
  share : α ≤ 32*R.avg (fun s => O.q s^2)
  active : ∀ s ∈ R.dom, O.triangleScore R l s ≤ 145
  ambient : ∀ s ∈ Q.dom, O.triangleScore R l s ≤ 96*d*speed i^2

theorem resize_controlled {O : Orbit (R.blend Q i) ι r A δ} {d : ℝ}
    (bal : O.Controlled l α d) (big : 200 ≤ d) :
    ∃ O' : Orbit (R.blend Q i) ι r (d*speed i) δ, O'.Controlled l α d := by
  have short (s) (hs : s ∈ (R.blend Q i).dom) : O.q s ≤ d*speed i := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (speed_pos _).le)
    apply (O.triangleScore_q R l s).trans
    rw [mul_pow]
    rcases mem_union.mp hs with h|h
    · exact (bal.active s h).trans (le_trans (by nlinarith only [big] : (145:ℝ) ≤ d^2)
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (speed_ge i))))
    exact (bal.ambient s h).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact ⟨O.resize _ short,bal.lazy,bal.share,bal.active,bal.ambient⟩

end Orbit

namespace Trial
variable (L : Trial W Q T m n τ ρ)

theorem triangle_balance (ap : 0 < α) (dp : 0 ≤ δ) (rp : 2*ρ ≤ α) (hi : i < m)
    (lim : 32 ≤ α*τ*(speed i*δ)^2) {B : Choice T}
    (opt : ∀ A, (1+α)*L.value i A < L.value (i+1) B) (lp : 0 < l) (hl : l ≤ r) :
    ∃ (A : Choice T) (h : L.Share i A α δ), A.law.Lazy ∧
      ∀ s ∈ T, h.orbit.triangleScore A.law l s ≤ 145 := by
  let t := L.alpha
  let : Nonempty ↥T := ⟨⟨1,t.unit⟩⟩
  let A := Choice.varied t B
  have b (x) : L.Share i (A x) α δ := ⟨ap,dp,hi.le,lim,L.active ap rp hi opt x⟩
  let O := fun x => (b x).orbit
  let f := fun x (s : ↥T) => (O x).triangleScore (A x).law l s.val
  have ct (j : ↥T) : Continuous (fun x => f x j) :=
    Orbit.triangleScore_cont ((Choice.varied_family t B).blend Q i) (Choice.varied_family t B)
      O W.act (fun _ => rfl)
      (fun s => W.toMoves.jump_cont (L.vector_cont i (Choice.varied_family t B) b) s) lp j.val
  have avg (x) : (Cube.vote x).avg (f x) ≤ 48 := by
    have e := Choice.varied_vote t B x _ ((O x).triangleScore_nn (A x).law l)
    have a := (A x).law.blend_left Q i ((O x).triangleScore_nn (A x).law l)
    change (Cube.vote x).avg (f x) ≤ 8*(A x).law.avg ((O x).triangleScore (A x).law l) at e
    linarith only [e,a,(O x).triangleScore_avg (Law.blend_dominated (A x).law Q i) lp
      (show l ≤ 2*r by omega)]
  obtain ⟨x,bd⟩ := Cube.balance f ct (fun x j => (O x).triangleScore_nn _ _ _) (by norm_num) avg
  exact ⟨A x,b x,Choice.varied_lazy t B x,fun s hs => (bd ⟨s,hs⟩).trans (by norm_num)⟩

theorem triangle_controlled (s : Alphabet S)
    (L : Trial W (Choice.flat s).law T m n τ ρ)
    (ap : 0 < α) (dp : 0 ≤ δ) (rp : 2*ρ ≤ α) (hi : i < m)
    (lim : 32 ≤ α*τ*(speed i*δ)^2) {B : Choice T}
    (opt : ∀ A, (1+α)*L.value i A < L.value (i+1) B) (lp : 0 < l) (hl : l ≤ r)
    {D : ℕ} (size : S.card ≤ D) (big : 200 ≤ (D:ℝ)) :
    ∃ (A : Choice T)
      (O : Orbit (A.law.blend (Choice.flat s).law i) ι r (D*speed i) δ),
      O.Controlled l α D := by
  obtain ⟨A,h,lazy,act⟩ := L.triangle_balance ap dp rp hi lim opt lp hl
  let Q := (Choice.flat s).law
  let O := h.orbit
  let f := O.triangleScore A.law l
  refine ⟨A,Orbit.resize_controlled (O := O) (l := l)
    ⟨lazy,h.active,by rw [A.dom]; exact act,?_⟩ big⟩
  intro z hz
  have a := A.law.blend_right Q i (O.triangleScore_nn A.law l)
  have e := O.triangleScore_avg (Law.blend_dominated A.law Q i) lp (show l ≤ 2*r by omega)
  have c : Q.avg f ≤ 6*speed i^2 := by
    unfold f
    linarith only [a,mul_le_mul_of_nonneg_left e (sq_nonneg (speed i))]
  have b : f z ≤ (S.card:ℝ)*Q.avg f := Law.uniform_le ⟨_,s.unit⟩ f
    (fun _ _ => O.triangleScore_nn _ _ _) hz
  apply b.trans
  calc
    _ ≤ (D:ℝ)*(6*speed i^2) := mul_le_mul (Nat.cast_le.mpr size) c
      (Q.ge fun _ _ => O.triangleScore_nn _ _ _) (by positivity)
    _ ≤ _ := by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (sq_nonneg (speed i))]

end Trial
end BGT.Walks
