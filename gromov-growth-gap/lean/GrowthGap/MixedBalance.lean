module
public import GrowthGap.MixedScores

/-! A single choice of active weights gives simultaneous uniform control
of translations and of the conjugation action on the mixed covariance. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q R : Law G} {r m n i l : ℕ} {S T : Finset G} {τ ρ α δ A : ℝ} {W : Window P ι r}

namespace Trial
variable (L : Trial W Q T m n τ ρ)

theorem balance (ap : 0 < α) (dp : 0 ≤ δ) (rp : 2*ρ ≤ α) (hi : i < m)
    (lim : 32 ≤ α*τ*(speed i*δ)^2) {B : Choice T}
    (opt : ∀ A, (1+α)*L.value i A < L.value (i+1) B) (lp : 0 < l) (hl : l ≤ r) :
    ∃ (A : Choice T) (h : L.Share i A α δ), A.law.Lazy ∧
      ∀ s ∈ T, h.orbit.score l s ≤ 145 := by
  let t := L.alpha
  let : Nonempty ↥T := ⟨⟨1,t.unit⟩⟩
  let A := Choice.varied t B
  have b (x) : L.Share i (A x) α δ := ⟨ap,dp,hi.le,lim,L.active ap rp hi opt x⟩
  let O := fun x => (b x).orbit
  let f := fun x (s : ↥T) => (O x).score l s.val
  have ct (j : ↥T) : Continuous (fun x => f x j) :=
    Orbit.score_cont ((Choice.varied_family t B).blend Q i) O W.act (fun _ => rfl)
      (fun s => W.toMoves.jump_cont (L.vector_cont i (Choice.varied_family t B) b) s) lp j.val
  have avg (x) : (Cube.vote x).avg (f x) ≤ 48 := by
    have e := Choice.varied_vote t B x _ ((O x).score_nn l)
    have a := (A x).law.blend_left Q i ((O x).score_nn l)
    change (Cube.vote x).avg (f x) ≤ 8*(A x).law.avg ((O x).score l) at e
    linarith only [e,a,(O x).score_avg (show l ≤ 2*r by omega)]
  obtain ⟨x,bd⟩ := Cube.balance f ct (fun x j => (O x).score_nn _ _) (by norm_num) avg
  exact ⟨A x,b x,Choice.varied_lazy t B x,fun s hs => (bd ⟨s,hs⟩).trans (by norm_num)⟩

end Trial

namespace Orbit
variable (O : Orbit (R.blend Q i) ι r A δ)

def resize (A' : ℝ) (short : ∀ s ∈ (R.blend Q i).dom, O.q s ≤ A') :
    Orbit (R.blend Q i) ι r A' δ := { O with short := short }

/-- Both score bounds are independent of alphabet size. -/
structure Balanced (l : ℕ) (α d : ℝ) : Prop where
  lazy : R.Lazy
  share : α ≤ 32*R.avg (fun s => O.q s^2)
  active : ∀ s ∈ R.dom, O.score l s ≤ 145
  ambient : ∀ s ∈ Q.dom, O.score l s ≤ 96*d*speed i^2

theorem resize_balanced {d : ℝ} (bal : O.Balanced l α d) (big : 200 ≤ d) :
    ∃ O' : Orbit (R.blend Q i) ι r (d*speed i) δ, O'.Balanced l α d := by
  have short (s) (hs : s ∈ (R.blend Q i).dom) : O.q s ≤ d*speed i := by
    have p := speed_pos i
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) p.le)
    apply (O.score_q l s).trans
    rw [mul_pow]
    rcases mem_union.mp hs with h|h
    · have h' := one_le_pow₀ (speed_ge i) (n := 2)
      exact (bal.active s h).trans (le_trans (by nlinarith only [big] : (145:ℝ) ≤ d^2)
        (le_mul_of_one_le_right (sq_nonneg _) h'))
    exact (bal.ambient s h).trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  exact ⟨O.resize _ short,bal.lazy,bal.share,bal.active,bal.ambient⟩

end Orbit

theorem Trial.balanced (s : Alphabet S)
    (L : Trial W (Choice.flat (s.power 2)).law T m n τ ρ)
    (ap : 0 < α) (dp : 0 ≤ δ) (rp : 2*ρ ≤ α) (hi : i < m)
    (lim : 32 ≤ α*τ*(speed i*δ)^2) {B : Choice T}
    (opt : ∀ A, (1+α)*L.value i A < L.value (i+1) B) (lp : 0 < l) (hl : l ≤ r)
    {D : ℕ} (size : (S^2).card ≤ D*S.card) (big : 200 ≤ (D:ℝ)) :
    ∃ (A : Choice T)
      (O : Orbit (A.law.blend (Choice.flat (s.power 2)).law i) ι r (D*speed i) δ),
      O.Balanced l α D := by
  obtain ⟨A,h,lazy,act⟩ := L.balance ap dp rp hi lim opt lp hl
  let Q := (Choice.flat (s.power 2)).law
  let O := h.orbit
  refine ⟨A,O.resize_balanced (l := l) ⟨lazy,h.active,by rw [A.dom]; exact act,?_⟩ big⟩
  have sub : S ⊆ (A.law.blend Q i).dom := fun _ hx =>
    mem_union_right _ (show _ ∈ S^2 from in_power s.unit hx (by decide))
  intro z hz
  have a := A.law.blend_right Q i (O.score_nn l)
  have e := O.score_avg (show l ≤ 2*r by omega)
  have c : Q.avg (O.score l) ≤ 6*speed i^2 := by
    linarith only [a,mul_le_mul_of_nonneg_left e (sq_nonneg (speed i))]
  apply (O.score_uniform hl s sub size hz).trans
  change 16*(D:ℝ)*Q.avg (O.score l) ≤ _
  linarith only [mul_le_mul_of_nonneg_left c (Nat.cast_nonneg D)]

end BGT.Walks
