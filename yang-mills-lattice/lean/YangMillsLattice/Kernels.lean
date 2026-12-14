import Mathlib

/-!
# Positive semidefinite kernels on a finite sample space

Finite-dimensional kernel calculus used by `GaussianSuperposition.lean`
(`NeutralMode.tex`, §2, proof of Theorem 2.1).

* `posSemidef_hadamard` — **Schur product theorem** for real matrices, derived from Mathlib's
  `Matrix.PosSemidef.kronecker` by restricting to the diagonal principal submatrix.
* `hprod` — entrywise product of a finite family of kernels, with positivity
  (`hprod_posSemidef`) and Loewner monotonicity (`hprod_sub_posSemidef`): if `0 ⪯ Bⱼ ⪯ Aⱼ`
  for all `j` then `∘ⱼ Bⱼ ⪯ ∘ⱼ Aⱼ`.
* `qf` — the real quadratic form `∑ᵤ ∑ᵥ x u * M u v * x v`.

The Loewner order is expressed directly as positive semidefiniteness of a difference.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace YangMillsLattice

variable {ι : Type*} [Fintype ι]

/-- **Schur product theorem** (real case): the Hadamard product of two positive semidefinite
matrices is positive semidefinite. It is the diagonal principal submatrix of the Kronecker
product. -/
theorem posSemidef_hadamard {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊙ B).PosSemidef := by
  have h := (hA.kronecker hB).submatrix (fun i : ι => (i, i))
  convert h using 1

/-- The all-ones kernel is positive semidefinite. -/
theorem posSemidef_ones : (Matrix.of fun (_ : ι) (_ : ι) => (1 : ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.ext fun i j => by simp
  · intro x
    have : star x ⬝ᵥ ((Matrix.of fun (_ : ι) (_ : ι) => (1 : ℝ)) *ᵥ x) = (∑ i, x i) ^ 2 := by
      simp [dotProduct, mulVec, sq, Finset.sum_mul]
    rw [this]
    positivity

/-- Entrywise (Hadamard) product of a finite family of kernels. -/
def hprod {J : Type*} (S : Finset J) (k : J → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun u v => ∏ j ∈ S, k j u v

omit [Fintype ι] in
@[simp] theorem hprod_apply {J : Type*} (S : Finset J) (k : J → Matrix ι ι ℝ) (u v : ι) :
    hprod S k u v = ∏ j ∈ S, k j u v := rfl

/-- A finite Hadamard product of positive semidefinite kernels is positive semidefinite. -/
theorem hprod_posSemidef {J : Type*} [DecidableEq J] (S : Finset J) (k : J → Matrix ι ι ℝ)
    (hk : ∀ j ∈ S, (k j).PosSemidef) : (hprod S k).PosSemidef := by
  induction S using Finset.induction_on with
  | empty =>
    have h : hprod (∅ : Finset J) k = Matrix.of fun (_ : ι) (_ : ι) => (1 : ℝ) := by
      ext u v; simp
    rw [h]; exact posSemidef_ones
  | @insert j S hj ih =>
    have h1 := ih (fun i hi => hk i (Finset.mem_insert_of_mem hi))
    have h2 := hk j (Finset.mem_insert_self j S)
    have h3 := posSemidef_hadamard h2 h1
    have h : hprod (insert j S) k = k j ⊙ hprod S k := by
      ext u v; simp [Finset.prod_insert hj]
    rw [h]; exact h3

/-- **Loewner monotonicity of Hadamard products.** If `0 ⪯ Bⱼ` and `Bⱼ ⪯ Aⱼ` for every `j ∈ S`,
then `∘_{j∈S} Bⱼ ⪯ ∘_{j∈S} Aⱼ`. -/
theorem hprod_sub_posSemidef {J : Type*} [DecidableEq J] (S : Finset J)
    (A B : J → Matrix ι ι ℝ) (hB : ∀ j ∈ S, (B j).PosSemidef)
    (hAB : ∀ j ∈ S, (A j - B j).PosSemidef) :
    (hprod S A - hprod S B).PosSemidef := by
  induction S using Finset.induction_on with
  | empty =>
    have h : hprod (∅ : Finset J) A - hprod ∅ B = 0 := by ext u v; simp
    rw [h]; exact Matrix.PosSemidef.zero
  | @insert j S hj ih =>
    have hBS : ∀ i ∈ S, (B i).PosSemidef := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hABS : ∀ i ∈ S, (A i - B i).PosSemidef :=
      fun i hi => hAB i (Finset.mem_insert_of_mem hi)
    have ih' := ih hBS hABS
    have hPB := hprod_posSemidef S B hBS
    have hPA : (hprod S A).PosSemidef := by
      have h := ih'.add hPB
      rwa [sub_add_cancel] at h
    have h1 := posSemidef_hadamard (hAB j (Finset.mem_insert_self j S)) hPA
    have h2 := posSemidef_hadamard (hB j (Finset.mem_insert_self j S)) ih'
    have h : hprod (insert j S) A - hprod (insert j S) B =
        (A j - B j) ⊙ hprod S A + B j ⊙ (hprod S A - hprod S B) := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, hadamard_apply, hprod_apply,
        Finset.prod_insert hj]
      ring
    rw [h]; exact h1.add h2

/-- The real quadratic form of a kernel. -/
def qf (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ u, ∑ v, x u * M u v * x v

theorem qf_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : ι → ℝ) : 0 ≤ qf M x := by
  have h := hM.dotProduct_mulVec_nonneg x
  simpa [qf, dotProduct, mulVec, Finset.mul_sum, mul_assoc] using h

theorem qf_sub (M N : Matrix ι ι ℝ) (x : ι → ℝ) : qf (M - N) x = qf M x - qf N x := by
  simp only [qf, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem qf_smul (c : ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) : qf (c • M) x = c * qf M x := by
  simp only [qf, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Loewner comparison of quadratic forms. -/
theorem qf_le_of_posSemidef_sub {M N : Matrix ι ι ℝ} (h : (N - M).PosSemidef) (x : ι → ℝ) :
    qf M x ≤ qf N x := by
  have := qf_nonneg h x
  rw [qf_sub] at this
  linarith

end YangMillsLattice
