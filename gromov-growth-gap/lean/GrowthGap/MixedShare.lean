module
public import GrowthGap.MixedSelection

/-! Extract a continuously varying normalized cocycle with a positive share
of energy on the active letters and small drift for the mixed walk. -/

@[expose] public noncomputable section
namespace BGT.Walks.Trial
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q : Law G} {r m n i : ℕ} {T : Finset G} {τ ρ α δ : ℝ} {W : Window P ι r}
  (L : Trial W Q T m n τ ρ) (i : ℕ) (A : Choice T)

structure Share (α δ : ℝ) : Prop where
  ap : 0 < α
  dp : 0 ≤ δ
  hi : i ≤ m
  lim : 32 ≤ α*τ*(speed i*δ)^2
  gain : α*L.value i A ≤ 32*τ*speed i^2*charge W A.law (L.state i A)

def scale := Real.sqrt (charge W (A.law.blend Q i) (L.state i A))

def vector := (L.scale i A)⁻¹ • L.state i A

def coarse := ∑ s ∈ P.dom, len (W.jump (L.vector i A) s)

theorem scale_sq : L.scale i A ^ 2 = charge W (A.law.blend Q i) (L.state i A) :=
  Real.sq_sqrt (charge_nn _ _ _)

theorem scale_cont {X : Type} [TopologicalSpace X] {B : X → Choice T}
    (c : Law.Family fun x => (B x).law) :
    Continuous (fun x => L.scale i (B x)) :=
  (W.toMoves.energy_cont (c.blend Q i) (L.state_cont i c)).sqrt

theorem jump_vec (s : G) : W.jump (L.vector i A) s = (L.scale i A)⁻¹ • W.jump (L.state i A) s := by
  rw [vector,Moves.jump,Moves.move,mulVec_smul,Moves.jump,Moves.move,smul_sub]

theorem drift_vec :
    (W.toMoves.withLaw (A.law.blend Q i)).drift (L.vector i A) =
      (L.scale i A)⁻¹ • (W.toMoves.withLaw (A.law.blend Q i)).drift (L.state i A) := by
  rw [Moves.drift,Moves.drift,← Law.mean_smul]
  exact Law.mean_congr _ fun s _ => L.jump_vec i A s

theorem charge_vec (R : Law G) :
    charge W R (L.vector i A) = charge W R (L.state i A) / L.scale i A^2 := by
  simp only [charge,L.jump_vec,len_smul,mul_pow,sq_abs,inv_pow,R.mul,div_eq_inv_mul]

theorem vec_add {x y : G} (hx : x ∈ P.dom^(4*r)) (hy : y ∈ P.dom^(4*r)) :
    W.jump (L.vector i A) (x*y) = W.jump (L.vector i A) x +
      shift (W.act x) *ᵥ W.jump (L.vector i A) y := by
  have supp : W.Supported r (L.vector i A) := fun j ne =>
    L.support_state i A j (fun e => ne (by simp [vector,e]))
  rw [Moves.jump,W.compose supp hx hy]
  simp only [Moves.jump,Moves.move,mulVec_sub]
  abel

variable {L i A}
namespace Share
variable (h : L.Share i A α δ)
include h

theorem energy :
    α*L.value i A ≤ 32*cost τ i*L.scale i A^2 := by
  rw [L.scale_sq,cost,mul_assoc,mul_assoc]
  have e : (speed i^2+1)*charge W (A.law.blend Q i) (L.state i A) =
      speed i^2*charge W A.law (L.state i A) + charge W Q (L.state i A) :=
    A.law.blend_times Q i _
  rw [e]
  linarith only [h.gain,mul_nonneg L.tau.le (charge_nn W Q (L.state i A))]

theorem pos : 0 < L.scale i A := by
  have p := mul_pos h.ap (L.rp.trans_le (L.floor i A))
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (by
    intro e
    have q := h.energy
    rw [← e,zero_pow (by decide : 2 ≠ 0),mul_zero] at q
    exact p.not_ge q)

theorem drift_sq :
    (cost τ i)^2*len ((W.toMoves.withLaw (A.law.blend Q i)).drift (L.state i A))^2 ≤
      L.value i A := by
  let U := W.toMoves.withLaw (A.law.blend Q i)
  let f := L.state i A
  have p := U.drift_from_gradient L.v (cost τ i) (L.cp i) f
  have b : len (U.gradient L.v (cost τ i) f) ≤ ρ := L.residual _ _ h.hi
  have c := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (L.cp i).le) (len_nn _))
    (p.trans (add_le_add (le_refl _) b)) 2
  change _ ≤ len (f-L.v)^2 + cost τ i*U.en f + ρ
  have e := mul_nonneg (L.cp i).le (U.en_nonneg f)
  have a : ρ^2 ≤ ρ := by nlinarith only [L.rp,L.small]
  change (cost τ i)^2*len (U.drift f)^2 ≤ _
  linarith only [e,a,c,sq_nonneg (len (f-L.v)-ρ),sq_nonneg (len (f-L.v)),L.rp]

theorem drift :
    len ((W.toMoves.withLaw (A.law.blend Q i)).drift (L.vector i A)) ≤ δ := by
  let d := len ((W.toMoves.withLaw (A.law.blend Q i)).drift (L.state i A))
  have p := h.pos
  have q := h.ap
  have t := L.tau
  have s := L.cp i
  have lim : 32 ≤ α*cost τ i*δ^2 := by
    unfold cost
    linarith only [h.lim,mul_nonneg (mul_nonneg q.le t.le) (sq_nonneg δ)]
  rw [L.drift_vec,len_scale _ (by positivity),inv_mul_le_iff₀ p]
  apply le_of_sq_le_sq _ (mul_nonneg p.le h.dp)
  rw [mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < α*cost τ i^2 by positivity)
  have e := (mul_le_mul_of_nonneg_left h.drift_sq q.le).trans h.energy
  change α*(cost τ i^2*d^2) ≤ _ at e
  change α*cost τ i^2*d^2 ≤ _
  linarith only [e,mul_le_mul_of_nonneg_right lim (mul_nonneg s.le (sq_nonneg (L.scale i A)))]

theorem norm : charge W (A.law.blend Q i) (L.vector i A) = 1 := by
  rw [L.charge_vec,← L.scale_sq,div_self (pow_ne_zero _ h.pos.ne')]

theorem active : α ≤ 32*charge W A.law (L.vector i A) := by
  rw [L.charge_vec,← mul_div_assoc,le_div_iff₀ (pow_pos h.pos _)]
  have t : 0 < τ*speed i^2 := mul_pos L.tau (pow_pos (speed_pos i) _)
  have p : τ*speed i^2*L.scale i A^2 ≤ L.value i A := by
    change _ ≤ len (L.state i A-L.v)^2 + cost τ i *
      charge W (A.law.blend Q i) (L.state i A) + ρ
    rw [← L.scale_sq,cost]
    linarith only [sq_nonneg (len (L.state i A-L.v)),L.rp,
      mul_nonneg L.tau.le (sq_nonneg (L.scale i A))]
  apply le_of_mul_le_mul_left _ t
  linarith only [h.gain,mul_le_mul_of_nonneg_left p h.ap.le]

def orbit (h : L.Share i A α δ) :
    Orbit (A.law.blend Q i) ι r (L.coarse i A) δ where
  act := W.act
  b := W.jump (L.vector i A)
  pos := W.pos
  unit := by rw [L.support_law]; exact W.unit
  inv := by rw [L.support_law]; exact W.inv
  zero := by rw [L.jump_vec,Moves.jump,W.on_center (L.support_state i A),sub_self,smul_zero]
  cocycle := by rw [L.support_law]; exact fun _ hx _ hy => L.vec_add i A hx hy
  short := by
    rw [L.support_law]
    exact fun s hs => single_le_sum (f := fun x => len (W.jump (L.vector i A) x))
      (fun _ _ => len_nn _) hs
  energy := h.norm
  drift := h.drift

end Share

theorem vector_cont (L : Trial W Q T m n τ ρ) (i : ℕ)
    {X : Type} [TopologicalSpace X] {B : X → Choice T}
    (c : Law.Family fun x => (B x).law) (b : ∀ x, L.Share i (B x) α δ) :
    Continuous (fun x => L.vector i (B x)) :=
  ((L.scale_cont i c).inv₀ (fun x => (b x).pos.ne')).smul (L.state_cont i c)

end BGT.Walks.Trial
