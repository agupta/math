module
public import GrowthGap.SignalDensity

/-! A triangular time average of the active second moments. The weights
give a one-sided comparison with the initial moment against every test
which does not increase under one more step of the walk. -/

@[expose] public noncomputable section
namespace BGT.Walks

open Finset Matrix Spectral Classical Law
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P R : Law G} {N i k l : ℕ} {A δ : ℝ}

omit [Group G] [DecidableEq G] in
theorem Law.dominated_self (P : Law G) : P.Dominated P :=
  ⟨Subset.rfl,fun _ h => by linarith only [P.ge fun s _ => h s]⟩

namespace Orbit
variable (O : Orbit P ι N A δ)

/-- Pick two times uniformly, keep the second if it does not exceed
the first, and otherwise use zero. An extra half of mass at zero
allows active laws of density up to two. -/
def triangle (R : Law G) (l : ℕ) : Law (ι → ℝ) :=
  if h : 0 < l then
    let T := uniform (range l) (nonempty_range_iff.mpr h.ne')
    (T.bind fun i => T.bind fun j =>
      if j ≤ i then O.marked R j else point 0).mix (point 0) 1 one_pos
  else point 0

theorem triangle_avg (R : Law G) (l : ℕ) {f : (ι → ℝ) → ℝ} (z : f 0 = 0) :
    2*(l:ℝ)^2*(O.triangle R l).avg f =
      ∑ i ∈ range l, ∑ j ∈ range (i+1), (O.marked R j).avg f := by
  by_cases h : 0 < l
  · rw [triangle,dite_eq_left h,mix_avg]
    let F (i j : ℕ) := (if j ≤ i then O.marked R j else point 0).avg f
    change 2*(l:ℝ)^2*((1*(((range l).card:ℝ)⁻¹ *
      ∑ i ∈ range l, ((range l).card:ℝ)⁻¹ * ∑ j ∈ range l, F i j) + f 0)/(1+1)) = _
    rw [card_range,← mul_sum,z]
    have a (i : ℕ) (hi : i ∈ range l) : (∑ j ∈ range l, F i j) =
        ∑ j ∈ range (i+1), (O.marked R j).avg f := by
      rw [← sum_filter_add_sum_filter_not (range l) (· ≤ i)]
      have e : (range l).filter (· ≤ i) = range (i+1) := by
        ext j
        simp only [mem_filter,mem_range]
        have := mem_range.mp hi
        omega
      rw [e,sum_eq_zero (s := (range l).filter (fun j => ¬ j ≤ i)) (f := F i)
        (fun j hj => by unfold F; rw [ite_eq_right (mem_filter.mp hj).2]; exact z),add_zero]
      exact sum_congr rfl fun j hj => by unfold F; rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [← sum_congr rfl a]
    have lp : 0 < (l:ℝ) := by positivity
    field_simp
    ring
  simp [Nat.eq_zero_of_not_pos h]

theorem marked_zero (dom : R.Dominated P) (f : (ι → ℝ) → ℝ) :
    (O.marked R 0).avg f = R.avg (fun s => f (O.b s)) := by
  rw [marked_avg,P.walk_zero]
  exact R.congr fun s hs => congrArg f (O.at_one (O.base (dom.sub hs)))

theorem marked_next (dom : R.Dominated P) (hi : i ≤ 2*N) (f : (ι → ℝ) → ℝ) :
    P.avg (fun s => (O.marked R i).avg (fun v => f (O.U s *ᵥ v))) =
      (O.marked R (i+1)).avg f := by
  rw [marked_avg,P.walk_succ]
  apply P.congr
  intro s hs
  rw [marked_avg]
  apply Law.congr
  intro x hx
  rw [walk_dom] at hx
  apply R.congr
  intro t ht
  have le : 1 ≤ 2*N := by have := O.pos; omega
  rw [O.act_act (in_power O.unit hs le) (O.pad hx hi) (in_power O.unit (dom.sub ht) le)]

theorem triangle_telescope (dom : R.Dominated P) (hl : l ≤ 2*N)
    {f : (ι → ℝ) → ℝ} (z : f 0 = 0) :
    2*(l:ℝ)^2*((O.triangle R l).avg f -
      P.avg (fun s => (O.triangle R l).avg (fun v => f (O.U s *ᵥ v)))) =
        (l:ℝ)*R.avg (fun s => f (O.b s)) - ∑ i ∈ range l, (O.marked R (i+1)).avg f := by
  rw [mul_sub,O.triangle_avg R l z,← P.mul]
  simp_rw [fun s => O.triangle_avg R l (f := fun v => f (O.U s *ᵥ v)) (by simp [z]),P.sum]
  rw [← O.marked_zero dom,← card_range l,← nsmul_eq_mul,← sum_const]
  rw [card_range,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have e : (∑ j ∈ range (i+1), P.avg fun s =>
      (O.marked R j).avg (fun v => f (O.U s *ᵥ v))) =
      ∑ j ∈ range (i+1), (O.marked R (j+1)).avg f := by
    exact sum_congr rfl fun j hj => O.marked_next dom (by
      have := mem_range.mp hi; have := mem_range.mp hj; omega) f
  rw [e,sum_range_succ' (fun j => (O.marked R j).avg f) i,
    sum_range_succ (fun j => (O.marked R (j+1)).avg f)]
  ring

/-- A nonnegative test which decreases under conjugation must already
have at least as large a mean on the original letters. -/
theorem triangle_le (dom : R.Dominated P) (lp : 0 < l) (hl : l ≤ 2*N)
    {f : (ι → ℝ) → ℝ} (z : f 0 = 0) (nn : ∀ v, 0 ≤ f v)
    (test : P.avg (fun s => (O.triangle R l).avg (fun v => f (O.U s *ᵥ v))) ≤
      (O.triangle R l).avg f) :
    (O.triangle R l).avg f ≤ R.avg (fun s => f (O.b s)) := by
  have terminal := mul_nonneg (show (0:ℝ) ≤ 2*(l:ℝ)^2 by positivity) (sub_nonneg.mpr test)
  rw [O.triangle_telescope dom hl z,sub_nonneg] at terminal
  have pos : 1 ≤ (l:ℝ) := by exact_mod_cast lp
  have first := R.ge (fun s _ => nn (O.b s))
  have b (i) (hi : i ∈ range l) : (∑ j ∈ range (i+1), (O.marked R j).avg f) ≤
      2*(l:ℝ)*R.avg (fun s => f (O.b s)) := by
    rw [sum_range_succ',O.marked_zero dom]
    have a : (∑ j ∈ range i, (O.marked R (j+1)).avg f) ≤
        ∑ j ∈ range l, (O.marked R (j+1)).avg f :=
      sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hi).le)
        (fun j _ _ => Law.ge _ fun _ _ => nn _)
    linarith only [a,terminal,mul_le_mul_of_nonneg_right pos first]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(l:ℝ)^2 by positivity)
  rw [O.triangle_avg R l z]
  refine (sum_le_sum b).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem triangle_lower (R : Law G) (kp : 0 < k)
    {f : (ι → ℝ) → ℝ} (z : f 0 = 0) (nn : ∀ v, 0 ≤ f v) :
    (O.marks R k).avg f ≤ 8*(O.triangle R (2*k)).avg f := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)^2 by positivity)
  rw [← mul_assoc,show (k:ℝ)^2*8 = 2*↑(2*k:ℕ)^2 by push_cast; ring,
    O.triangle_avg R _ z,sq, mul_assoc,O.marks_avg]
  have sub : (range k).image (k + ·) ⊆ range (2*k) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range] at hj ⊢
    omega
  calc
    _ = ∑ _ ∈ (range k).image (k + ·), ∑ j ∈ range k, (O.marked R j).avg f := by
      rw [sum_image (fun _ _ _ _ e => Nat.add_left_cancel e),sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ i ∈ (range k).image (k + ·), ∑ j ∈ range (i+1), (O.marked R j).avg f := by
      apply sum_le_sum
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => Law.ge _ fun _ _ => nn _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sum_nonneg fun _ _ =>
      Law.ge _ fun _ _ => nn _

theorem marked_energy (dom : R.Dominated P) (i : ℕ) :
    (O.marked R i).avg (fun w => len w ^ 2) ≤ 2 := by
  simp only [marked_avg,O.isometry,Law.const]
  exact (dom.bound _ (fun _ => sq_nonneg _)).trans_eq (by rw [O.energy,mul_one])

theorem triangle_energy (dom : R.Dominated P) (lp : 0 < l) :
    (O.triangle R l).avg (fun w => len w ^ 2) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*(l:ℝ)^2 by positivity)
  rw [O.triangle_avg R l (by simp)]
  have b (i) (hi : i ∈ range l) : (∑ j ∈ range (i+1),
      (O.marked R j).avg (fun w => len w ^ 2)) ≤ (l:ℝ)*2 := by
    refine (sum_le_sum fun j _ => O.marked_energy dom j).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mem_range.mp hi) (by norm_num)
  refine (sum_le_sum b).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

theorem triangle_mass (dom : R.Dominated P) (lp : 0 < l) :
    mass (O.triangle R l).cov ≤ 1 := by
  let V := O.triangle R l
  have nn : 0 ≤ V.avg (fun v => len v ^ 2) := V.ge fun _ _ => sq_nonneg _
  rw [← pairing_self]
  exact (V.pairing_le V).trans ((mul_le_of_le_one_left nn
    (O.triangle_energy dom lp)).trans (O.triangle_energy dom lp))

theorem triangle_comm (dom : R.Dominated P) (lp : 0 < l) (hl : l ≤ 2*N) :
    (l:ℝ) * P.avg (fun s => mass
      (O.U s * (O.triangle R l).cov - (O.triangle R l).cov * O.U s)) ≤ 2 := by
  let V := O.triangle R l
  let f := fun v : ι → ℝ => v ⬝ᵥ V.cov *ᵥ v
  have start : R.avg (fun s => f (O.b s)) ≤ 2 := by
    rw [← O.marked_zero dom]
    change (O.marked R 0).avg (fun v => v ⬝ᵥ V.cov *ᵥ v) ≤ 2
    rw [← pairing_cov]
    exact (V.pairing_le (O.marked R 0)).trans
      ((mul_le_of_le_one_right (Law.ge _ fun _ _ => sq_nonneg _)
        (O.triangle_energy dom lp)).trans (O.marked_energy dom _))
  have last : 0 ≤ ∑ i ∈ range l, (O.marked R (i+1)).avg f := by
    apply sum_nonneg
    intro i _
    exact Law.ge _ fun v _ => by
      unfold f
      rw [cov_form]
      exact V.ge fun _ _ => sq_nonneg _
  have mid : V.avg f = mass V.cov :=
    (V.pairing_cov V.cov).symm.trans (pairing_self _)
  have e := O.triangle_telescope dom hl (f := f) (by simp [f])
  change 2*(l:ℝ)^2*(V.avg f - P.avg (fun s => V.avg (fun v => f (O.U s *ᵥ v)))) = _ at e
  rw [mid] at e
  change (l:ℝ) * P.avg (fun s => mass (shift (O.act s) * V.cov - V.cov * shift (O.act s))) ≤ 2
  simp only [Law.cov_shift_energy,P.sub,P.const,P.mul]
  change (l:ℝ) * (2 * mass V.cov - 2*P.avg (fun s => V.avg (fun v => f (O.U s *ᵥ v)))) ≤ 2
  have pos : 0 < (l:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ pos
  linarith only [e,mul_le_mul_of_nonneg_left start pos.le,last]

theorem valid_triangle (dom : R.Dominated P) (hl : l ≤ N)
    (v : ι → ℝ) : O.Valid ((O.triangle R l).cov *ᵥ v) := by
  have zero : O.Valid 0 := by simp [Valid]
  have valid : ∀ w ∈ (O.triangle R l).dom, O.Valid w := by
    intro w hw
    rw [triangle] at hw
    split at hw
    · rcases mem_union.mp hw with a|a
      · obtain ⟨i,hi,hw⟩ := mem_biUnion.mp a
        obtain ⟨j,hj,hw⟩ := mem_biUnion.mp hw
        change j ∈ range l at hj
        dsimp only at hw
        split at hw
        · apply O.valid_edge ((mem_range.mp hj).le.trans hl)
          obtain ⟨x,hx,hs⟩ := mem_biUnion.mp hw
          obtain ⟨s,hs,eq⟩ := mem_biUnion.mp hs
          exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨s,dom.sub hs,eq⟩⟩
        rw [mem_singleton.mp hw]
        exact zero
      rw [mem_singleton.mp a]
      exact zero
    rw [mem_singleton.mp hw]
    exact zero
  rw [Law.cov_vec]
  constructor
  · rw [← Law.mean_mulVec]
    funext j
    apply Law.congr
    intro w hw
    simp only [mulVec_smul,(valid w hw).1]
  · intro x hx y hy
    rw [← Law.mean_mulVec,← Law.mean_mulVec,← Law.mean_mulVec]
    funext j
    apply Law.congr
    intro w hw
    simp only [mulVec_smul,(valid w hw).2 x hx y hy]

end Orbit
end BGT.Walks
