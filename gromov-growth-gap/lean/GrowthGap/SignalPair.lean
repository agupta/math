module
public import GrowthGap.MixedActivate

/-! Pairing an active increment with the covariance of the full mixed
walk. The two marginals of this pairing need not have the same law. -/

@[expose] public noncomputable section
namespace BGT.Walks.Orbit
open Finset Matrix Spectral Classical Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q : Law G} {N i j k : ℕ} {A δ : ℝ} (O : Orbit P ι N A δ) (R : Law G)

def hit (M : Matrix ι ι ℝ) : ℝ := R.avg fun s => O.b s ⬝ᵥ M *ᵥ O.b s

def marked (j : ℕ) : Law (ι → ℝ) :=
  (P.walk j).bind fun y => R.push (fun t => O.U y *ᵥ O.b t)

def marks (k : ℕ) : Law (ι → ℝ) :=
  if h : 0 < k then (uniform (range k) (nonempty_range_iff.mpr h.ne')).bind (O.marked R)
  else O.marked R 0

theorem hit_nn (j : ℕ) : 0 ≤ O.hit R (O.edge j).cov := by
  unfold hit
  simp only [cov_form]
  exact R.ge fun _ _ => (O.edge j).ge fun _ _ => sq_nonneg _

theorem hit_sum (k : ℕ) :
    (k:ℝ)*O.hit R (O.M k) = ∑ j ∈ range k, O.hit R (O.edge j).cov := by
  unfold hit M
  simp only [cov_form]
  rw [← R.mul]
  simp_rw [O.sample_avg]
  rw [R.sum]

theorem marked_avg (j : ℕ) (f : (ι → ℝ) → ℝ) :
    (O.marked R j).avg f = (P.walk j).avg fun y => R.avg fun t => f (O.U y *ᵥ O.b t) := rfl

theorem marks_avg (k : ℕ) (f : (ι → ℝ) → ℝ) :
    (k:ℝ)*(O.marks R k).avg f = ∑ j ∈ range k, (O.marked R j).avg f := by
  by_cases h : 0 < k
  · rw [marks,dite_eq_left h]
    change (k:ℝ)*(((range k).card:ℝ)⁻¹ * ∑ j ∈ range k, (O.marked R j).avg f) = _
    rw [card_range,← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne'),one_mul]
  simp [Nat.eq_zero_of_not_pos h]

theorem pair_marked (sym : P.Symm) (hi : i ≤ N) (hj : j ≤ N) :
    pairing (O.edge i).cov (O.marked R j).cov = O.hit R (O.edge (j+i)).cov := by
  have e : ∀ y ∈ (P.walk j).dom, ∀ t : G, ∀ x ∈ (P.walk i).dom, ∀ s ∈ P.dom,
      ((O.U y *ᵥ O.b t) ⬝ᵥ (O.U x *ᵥ O.b s)) =
      O.b t ⬝ᵥ O.U (y⁻¹*x) *ᵥ O.b s := by
    intro y hy t x hx s hs
    rw [walk_dom] at hx hy
    have le : 1 ≤ 2*N := by have := O.pos; omega
    rw [← moved_dot (O.act y) (O.b t) (O.U (y⁻¹*x) *ᵥ O.b s)]
    change _ = (O.U y *ᵥ O.b t) ⬝ᵥ (O.U y *ᵥ (O.U (y⁻¹*x) *ᵥ O.b s))
    rw [← O.act_act (O.pad hy (by omega))
      (mem_power_le O.unit (inv_power O.inv hy) hx (by omega)) (in_power O.unit hs le),
      mul_inv_cancel_left]
  rw [overlap,marked_avg,hit]
  simp only [cov_form,edge_avg,walk_add]
  rw [R.swap (P.walk j) (fun t y => (P.walk i).avg fun x =>
    P.avg fun s => (O.b t ⬝ᵥ O.U (y*x) *ᵥ O.b s)^2)]
  rw [← P.walk_symm sym j (fun y => R.avg fun t => (P.walk i).avg fun x =>
    P.avg fun s => (O.b t ⬝ᵥ O.U (y*x) *ᵥ O.b s)^2)]
  exact (P.walk j).congr fun y hy => R.congr fun t _ =>
    (P.walk i).congr fun x hx => P.congr fun s hs => congrArg (· ^ 2) (e y hy t x hx s hs)

theorem pair_marks (sym : P.Symm) (kp : 0 < k) (hk : k ≤ N) (hi : i < k) :
    pairing (O.edge i).cov (O.marks R k).cov ≤ 2*O.hit R (O.M (2*k)) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr kp)
  rw [pairing_cov,O.marks_avg,← mul_assoc,show (k:ℝ)*2 = ↑(2*k:ℕ) by push_cast; ring,O.hit_sum]
  calc
    _ = ∑ j ∈ (range k).image (· + i), O.hit R (O.edge j).cov := by
      rw [sum_image (fun _ _ _ _ a => Nat.add_right_cancel a)]
      exact sum_congr rfl fun j hj => ((O.marked R j).pairing_cov _).symm.trans
        (O.pair_marked R sym (by omega) (by have := mem_range.mp hj; omega))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        rw [mem_range] at hp ⊢
        omega
      exact fun _ _ _ => O.hit_nn _ _

omit [DecidableEq ι] in
theorem pair_flip (B C : Matrix ι ι ℝ) : pairing B C = pairing C B := by
  unfold pairing
  simp_rw [mul_comm (B _ _) (C _ _)]

theorem pair_mixed (sym : P.Symm) (kp : 0 < k) (hk : k ≤ N) :
    pairing (O.marks R k).cov (O.M k) ≤ 2*O.hit R (O.M (2*k)) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr kp)
  rw [M,pairing_cov,O.sample_avg]
  have e (i) (hi : i ∈ range k) :
      (O.edge i).avg (fun w => w ⬝ᵥ (O.marks R k).cov *ᵥ w) ≤ 2*O.hit R (O.M (2*k)) := by
    rw [← pairing_cov,pair_flip]
    exact O.pair_marks R sym kp hk (mem_range.mp hi)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum e

theorem marks_le (kp : 0 < k) (f : (ι → ℝ) → ℝ) (nn : ∀ v, 0 ≤ f v)
    (dom : ∀ g : G → ℝ, (∀ s, 0 ≤ g s) → R.avg g ≤ 2*P.avg g) :
    (O.marks R k).avg f ≤ 2*(O.sample k).avg f := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr kp)
  rw [O.marks_avg,mul_left_comm,O.sample_avg,mul_sum]
  apply sum_le_sum
  intro i _
  rw [O.marked_avg,O.edge_avg,← Law.mul]
  exact Law.mono _ fun _ _ => dom _ fun _ => nn _

theorem marks_mass (sym : P.Symm) (kp : 0 < k) (hk : k ≤ N)
    (dom : ∀ g : G → ℝ, (∀ s, 0 ≤ g s) → R.avg g ≤ 2*P.avg g) :
    mass (O.marks R k).cov ≤ 4*O.hit R (O.M (2*k)) := by
  have t := O.pair_mixed R sym kp hk
  rw [← pairing_self,overlap]
  rw [M,overlap] at t
  exact (O.marks_le R kp _ (fun _ => Law.ge _ fun _ _ => sq_nonneg _) dom).trans
    (by linarith only [t])

end BGT.Walks.Orbit
