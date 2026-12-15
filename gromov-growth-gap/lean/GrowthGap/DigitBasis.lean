module
public import GrowthGap.DigitCode

/-! A pool with no long binary code has a small dissociated subset
that spans the whole pool with coefficients from {-1,0,1}. -/

@[expose] public noncomputable section
namespace BGT.Digits
open Submodule Finset Classical

variable {A : Type} [AddCommGroup A] {n m k l : ℕ} {S : Set A}
  {F : Fin n → A} {x y : A}

def Box (F : Fin n → A) (k : ℕ) (x : A) :=
  ∃ a : Fin n → ℤ, (∀ i, (a i).natAbs ≤ k) ∧ combo F a = x

theorem Box.sub (h : Box F k x) (t : Box F l y) : Box F (k+l) (x-y) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := t
  exact ⟨_,fun i => (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ha i) (hb i)),
    (sub_combo F a b).symm⟩

theorem Box.mem (h : Box F k x) : x ∈ span ℤ (Set.range F) := by
  obtain ⟨a,_,rfl⟩ := h
  exact sum_mem fun i _ => (span ℤ (Set.range F)).smul_mem _
    (subset_span (Set.mem_range_self i))

theorem binary_diff (F : Fin n → A) (u v : Fin n → Fin 2) :
    Box F 1 (encode F 2 u - encode F 2 v) := by
  unfold encode
  rw [sub_combo]
  exact ⟨_,fun i => by omega,rfl⟩

theorem split_code (x : A) (F : Fin n → A) (u : Fin (n+1) → Fin 2) :
    encode (Fin.cons x F) 2 u =
      ((u 0).val : ℤ) • x + encode F 2 (fun i => u i.succ) := by
  simp only [encode,combo,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem extend_code (inj : Function.Injective (encode F 2))
    (out : ¬ Box F 1 x) : Function.Injective (encode (Fin.cons x F) 2) := by
  intro u v eq
  rw [split_code,split_code] at eq
  have same : u 0 = v 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · rw [show (u 0).val = 0 by omega,show (v 0).val = 1 by omega,
        Nat.cast_zero,Nat.cast_one,zero_smul,one_smul,zero_add] at eq
      exact out ((sub_eq_of_eq_add eq) ▸ binary_diff F (fun i => u i.succ) (fun i => v i.succ))
    · rw [show (u 0).val = 1 by omega,show (v 0).val = 0 by omega,
        Nat.cast_zero,Nat.cast_one,zero_smul,one_smul,zero_add] at eq
      exact out ((sub_eq_of_eq_add eq.symm) ▸ binary_diff F (fun i => v i.succ) (fun i => u i.succ))
  rw [same] at eq
  have tail := inj (add_left_cancel eq)
  funext i
  exact Fin.cases same (fun j => congrFun tail j) i

def Blocked (S : Set A) (m : ℕ) :=
  ∀ F : Fin m → A, (∀ i, F i ∈ S) → ¬ Function.Injective (encode F 2)

theorem Blocked.basis (h : Blocked S m) :
    ∃ n < m, ∃ F : Fin n → A, ∀ x ∈ S, Box F 1 x := by
  induction m with
  | zero =>
    exact (h Fin.elim0 (fun i => Fin.elim0 i) (fun _ _ _ => Subsingleton.elim _ _)).elim
  | succ m ih =>
    by_cases small : Blocked S m
    · obtain ⟨n,lt,t⟩ := ih small
      exact ⟨n,Nat.lt_succ_of_lt lt,t⟩
    unfold Blocked at small
    push Not at small
    obtain ⟨F,mem,inj⟩ := small
    refine ⟨m,Nat.lt_succ_self m,F,?_⟩
    intro x hx
    by_contra bad
    exact h (Fin.cons x F) (fun i => Fin.cases (by simpa) (fun j => by simpa using mem j) i)
      (extend_code inj bad)

theorem Blocked.spanning (h : Blocked S m) (full : span ℤ S = ⊤) :
    ∃ n < m, ∃ F : Fin n → A, span ℤ (Set.range F) = ⊤ := by
  obtain ⟨k,lt,F,box⟩ := h.basis
  exact ⟨k,lt,F,top_unique (full ▸ span_le.mpr (fun x hx => (box x hx).mem) :
    ⊤ ≤ span ℤ (Set.range F))⟩

end BGT.Digits
