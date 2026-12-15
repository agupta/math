module
public import GrowthGap.GapCharacter
public import GrowthGap.TraceExpansion
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! A complex eigencharacter detected on the integral character module.
The nonvanishing argument takes integral coordinates in the lattice
spanned by the finitely many complex coefficients. -/

@[expose] public noncomputable section
namespace BGT.Gap.Characters
open Module Matrix Classical Finset

variable {ι K : Type} [Group K] [Fintype ι] {r : ℕ}

theorem val_sum (a : ι → ℤ) (b : ι → Characters K) (x : K) :
    val (∑ i, a i • b i) x = ∑ i, a i * val (b i) x := by
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [val]
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    change (a j • b j + ∑ i ∈ s, a i • b i) (Additive.ofMul x) = _
    rw [AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply, zsmul_eq_mul]
    exact congrArg (a j * val (b j) x + ·) ih

theorem complex_nonzero (b : Basis ι ℤ (Characters K)) (v : ι → ℂ) (nz : v ≠ 0) :
    ∃ x : K, ∑ i, (val (b i) x : ℂ) * v i ≠ 0 := by
  by_contra! h
  let L := Submodule.span ℤ (Set.range v)
  let : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range v)
  let : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let w : ι → L := fun i => ⟨v i,Submodule.subset_span (Set.mem_range_self i)⟩
  let e := Module.finBasis ℤ L
  have eq (x : K) : ∑ i, val (b i) x • w i = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Submodule.coe_zero,zsmul_eq_mul,w] using h x
  have coord (j : Fin (finrank ℤ L)) (i : ι) : e.coord j (w i) = 0 := by
    apply Fintype.linearIndependent_iff.mp b.linearIndependent (fun l => e.coord j (w l)) _ i
    apply ext
    intro x
    have z := congrArg (e.coord j) (eq x)
    rw [map_sum,map_zero] at z
    rw [val_sum,zero]
    simpa only [map_smul,smul_eq_mul,mul_comm] using z
  apply nz
  funext i
  have wi : w i = 0 := e.repr.injective (by
    rw [map_zero]
    exact Finsupp.ext (fun j => coord j i))
  exact congrArg Subtype.val wi

theorem action_unit (σ : MulAut K) : IsUnit (action σ) := by
  refine ⟨⟨action σ,action σ⁻¹,?_,?_⟩,rfl⟩
  · apply LinearMap.ext
    intro f
    apply ext
    intro x
    rw [mul_apply_eq_comp,one_apply_eq_self,action_apply,action_apply,MulAut.inv_apply_self]
  apply LinearMap.ext
  intro f
  apply ext
  intro x
  rw [mul_apply_eq_comp,one_apply_eq_self,action_apply,action_apply,MulAut.apply_inv_self]

structure Expanding (σ : MulAut K) (M : ℕ) where
  z : ℂ
  big : 3 < ‖z‖^M
  f : K → ℂ
  add : ∀ x y, f (x*y) = f x + f y
  nonzero : ∃ x, f x ≠ 0
  scale : ∀ x, f (σ x) = z * f x

variable [DecidableEq ι]

theorem eigen (σ : MulAut K) (b : Basis ι ℤ (Characters K)) {z : ℂ}
    (mem : z ∈ spectrum ℂ (Spectrum.embed ((LinearMap.toMatrixAlgEquiv b) (action σ))))
    {M : ℕ} (big : 3 < ‖z‖^M) : Nonempty (Expanding σ M) := by
  let A := LinearMap.toMatrixAlgEquiv b (action σ)
  let B := Spectrum.embed A
  have sp : z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' B) := by
    rw [AlgEquiv.spectrum_eq]
    exact mem
  obtain ⟨v,hv⟩ := (End.hasEigenvalue_iff_mem_spectrum.mpr sp).exists_hasEigenvector
  have eq : B *ᵥ v = z • v := hv.apply_eq_smul
  let f : K → ℂ := fun x => ∑ i, (val (b i) x : ℂ) * v i
  refine ⟨z,big,f,?_,complex_nonzero b v hv.2,?_⟩
  · intro x y
    simp only [f,mul,Int.cast_add,add_mul,sum_add_distrib]
  intro x
  have col (j : ι) :
      (val (b j) (σ x) : ℂ) = ∑ i, (val (b i) x : ℂ) * B i j := by
    have c := val_sum (fun i => A i j) b x
    have t : ∑ i, A i j • b i = action σ (b j) := by
      simp only [A,LinearMap.toMatrixAlgEquiv_apply,b.sum_repr]
    rw [t,action_apply] at c
    rw [c,Int.cast_sum]
    apply sum_congr rfl
    intro i _
    change (↑(A i j * val (b i) x) : ℂ) = (val (b i) x : ℂ) * ↑(A i j)
    rw [Int.cast_mul,mul_comm]
  unfold f
  simp_rw [col,sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  have e : (∑ j, B i j * v j) = z * v i := congrFun eq i
  rw [e,mul_left_comm]

omit [DecidableEq ι] in
theorem alternative (σ : MulAut K) (e : Characters K →ₗ[ℤ] (ι → ℤ))
    (inj : Function.Injective e) (hr : 0 < r) (rank : Fintype.card ι ≤ r) :
    (∃ t k : ℕ, 0 < t ∧ (action σ ^ t - 1)^k = 0) ∨
      Nonempty (Expanding σ (24*r^2)) := by
  let V := Characters K
  let : Module.Finite ℤ V := Module.Finite.of_injective e inj
  let : Module.Free ℤ V := Module.Free.of_equiv (LinearEquiv.ofInjective e inj).symm
  let b := Module.finBasis ℤ V
  have bound : Fintype.card (Fin (finrank ℤ V)) ≤ r := by
    have d := LinearMap.finrank_le_finrank_of_injective (f := e) inj
    rw [finrank_pi] at d
    rw [Fintype.card_fin]
    exact d.trans rank
  let u := LinearMap.toMatrixAlgEquiv b
  let A := u (action σ)
  by_cases small : ∀ z ∈ spectrum ℂ (Spectrum.embed A), ‖z‖^(24*r^2) ≤ 3
  · obtain ⟨t,k,ht,h⟩ := Spectrum.unipotent A ((action_unit σ).map u) hr bound small
    exact .inl ⟨t,k,ht,u.injective (by rw [map_pow,map_sub,map_pow,map_one,map_zero]; exact h)⟩
  push Not at small
  obtain ⟨z,hz,big⟩ := small
  exact .inr (eigen σ b hz big)

end BGT.Gap.Characters
