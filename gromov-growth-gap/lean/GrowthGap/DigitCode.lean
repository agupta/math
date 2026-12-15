module
public import GrowthGap.DigitPower
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite

/-! Digit coding in a descending sequence of submodules. -/

@[expose] public noncomputable section
namespace BGT.Digits
open Submodule Finset Classical
open scoped Pointwise

variable {A : Type} [AddCommGroup A] {n m b p : ℕ}

def combo (F : Fin n → A) (a : Fin n → ℤ) := ∑ i, a i • F i

def encode (F : Fin n → A) (q : ℕ) (u : Fin n → Fin q) :=
  combo F fun i => ((u i).val : ℤ)

theorem sub_combo (F : Fin n → A) (a b : Fin n → ℤ) :
    combo F a - combo F b = combo F fun i => a i - b i := by
  simp only [combo,sub_smul,sum_sub_distrib]

theorem separate (C : ℕ → Submodule ℤ A) (h : Antitone C) (X : Fin n → A)
    (mem : ∀ i, X i ∈ C i.val)
    (out : ∀ i, ∀ a : ℤ, a ≠ 0 → a.natAbs < b → a • X i ∉ C (i.val+1)) :
    Function.Injective (encode X b) := by
  intro u v eq
  let a := fun i => ((u i).val : ℤ) - (v i).val
  have zero : combo X a = 0 := (sub_combo X _ _).symm.trans (sub_eq_zero.mpr eq)
  by_contra ne
  let T := univ.filter (fun i => u i ≠ v i)
  have ex : T.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := T.min' ex
  have hi : u i ≠ v i := (mem_filter.mp (T.min'_mem ex)).2
  have nz : a i ≠ 0 := by unfold a; omega
  apply out i (a i) nz (by unfold a; omega)
  unfold combo at zero
  rw [← add_sum_erase _ _ (mem_univ i)] at zero
  rw [eq_neg_of_add_eq_zero_left zero]
  apply (C _).neg_mem
  apply sum_mem
  intro j hj
  by_cases e : u j = v j
  · rw [show a j = 0 by simp [a,e],zero_smul]
    exact (C _).zero_mem
  have le : i ≤ j := T.min'_le j (mem_filter.mpr ⟨mem_univ _,e⟩)
  have diff := (mem_erase.mp hj).1
  apply (C _).smul_mem
  exact h (by omega : i.val+1 ≤ j.val) (mem j)

theorem chain_code {S : ℕ → Set A} (fin : ∀ k, (S k).Finite)
    (down : Antitone fun k => span ℤ (S k)) (hp : p.Prime)
    (step : ∀ k, span ℤ (S (k+1)) ≤ (p : ℤ)^(b+1) • span ℤ (S k))
    {y : A} (endpt : y ∈ span ℤ (S n)) (d : p ∣ addOrderOf y) :
    ∃ X : Fin n → A, (∀ i, X i ∈ S i.val) ∧ Function.Injective (encode X (2^(b+1))) := by
  have ex (i : Fin n) := digit hp d (fin i.val) (step i.val (down i.isLt endpt))
  choose X mem out using ex
  refine ⟨X,mem,separate (fun k => span ℤ (S k)) down X
    (fun i => subset_span (mem i)) ?_⟩
  exact fun i a nz lt h => out i a nz lt (step i.val h)

end BGT.Digits
