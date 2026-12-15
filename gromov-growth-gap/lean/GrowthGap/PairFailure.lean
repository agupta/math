module
public import GrowthGap.PairReverse

/-! Elementary bounds on the chance that one or more tests fail. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Classical

def miss (p : Prop) : ℝ := if p then 0 else 1

theorem miss_nn (p : Prop) : 0 ≤ miss p := by unfold miss; split <;> norm_num

theorem miss_sq (p : Prop) : miss p^2 = miss p := by unfold miss; split <;> norm_num

theorem miss_bound {p : Prop} {a c : ℝ} (nn : 0 ≤ c) (ok : c ≤ a → p) :
    a*miss p ≤ c := by
  by_cases h : p
  · simpa only [miss,ite_eq_left h,mul_zero] using nn
  simpa only [miss,ite_eq_right h,mul_one] using (lt_of_not_ge (mt ok h)).le

namespace Law
variable {X ι : Type} (P : Law X) {p q : X → Prop} {a b : ℝ}

def failure (p : X → Prop) := P.avg (fun x => miss (p x))

theorem fail_of (h : ∀ x ∈ P.dom, q x → p x) : P.failure p ≤ P.failure q := by
  apply P.mono
  intro x hx
  by_cases a : q x
  · simp [miss,a,h _ hx a]
  simp only [miss,ite_eq_right a]
  split <;> norm_num

theorem fail_and (p q : X → Prop) :
    P.failure (fun x => p x ∧ q x) ≤ P.failure p + P.failure q := by
  rw [failure,failure,failure,← P.add]
  apply P.mono
  intro x _
  by_cases a : p x <;> by_cases b : q x <;> norm_num [miss,a,b]

theorem fail_all (I : Finset ι) (p : ι → X → Prop)
    (bound : ∀ i ∈ I, P.failure (p i) ≤ a) :
    P.failure (fun x => ∀ i ∈ I, p i x) ≤ I.card*a := by
  have t : P.failure (fun x => ∀ i ∈ I, p i x) ≤ P.avg (fun x => ∑ i ∈ I, miss (p i x)) := by
    apply P.mono
    intro x _
    by_cases h : ∀ i ∈ I, p i x
    · rw [miss,ite_eq_left h]
      exact sum_nonneg fun _ _ => miss_nn _
    rw [miss,ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,neg⟩ := h
    exact (show (1:ℝ) ≤ miss (p i x) by simp [miss,neg]).trans
      (single_le_sum (f := fun j => miss (p j x)) (fun _ _ => miss_nn _) hi)
  rw [P.sum] at t
  exact t.trans ((sum_le_sum bound).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem fail_markov (ap : 0 < a) {f : X → ℝ} (nn : ∀ x ∈ P.dom, 0 ≤ f x)
    (ok : ∀ x ∈ P.dom, f x ≤ a → p x) (bd : P.avg f ≤ a*b) :
    P.failure p ≤ b := by
  apply le_of_mul_le_mul_left _ ap
  rw [failure,← P.mul]
  exact (P.mono fun _ hx => miss_bound (nn _ hx) (ok _ hx)).trans bd

end Law
end BGT.Walks
