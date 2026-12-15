module
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic

/-! Digit spacing in an abelian group. An element whose additive order
is divisible by p (including infinite order) detects every finitely
generated subgroup containing it modulo some p-multiple. -/

@[expose] public noncomputable section
namespace BGT.Digits
open Submodule
open scoped Pointwise

variable {A : Type} [AddCommGroup A] {p b : ℕ} {x y : A} {S : Set A}

theorem order_prime (ne : y ≠ 0) : ∃ p : ℕ, p.Prime ∧ p ∣ addOrderOf y := by
  apply Nat.exists_prime_and_dvd
  intro h
  have eq := addOrderOf_nsmul_eq_zero y
  rw [h,one_smul] at eq
  exact ne eq

theorem not_surj (hp : p.Prime) (d : p ∣ addOrderOf y)
    {C : Submodule ℤ A} (fg : C.FG) (hy : y ∈ C) : ¬ C ≤ (p : ℤ) • C := by
  intro le
  rw [← ideal_span_singleton_smul] at le
  obtain ⟨r,h,k⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ C fg le
  have dv := Int.ofNat_dvd.mpr d
  have dr := dv.trans (addOrderOf_dvd_iff_zsmul_eq_zero.mpr (k y hy))
  have one := Int.dvd_sub dr (Ideal.mem_span_singleton.mp h)
  rw [sub_sub_cancel] at one
  exact hp.not_dvd_one (Int.ofNat_dvd.mp one)

theorem first_power (hp : p.Prime) (d : p ∣ addOrderOf y)
    (fg : S.Finite) (hy : y ∈ (p : ℤ)^(b+1) • span ℤ S) :
    ∃ x ∈ S, (p : ℤ)^b • x ∉ (p : ℤ)^(b+1) • span ℤ S := by
  by_contra! h
  rw [pow_succ',mul_smul] at hy
  let C := (p : ℤ)^b • span ℤ S
  have mem : y ∈ C := by
    obtain ⟨z,hz,rfl⟩ := (mem_smul_pointwise_iff_exists y (p : ℤ) C).mp hy
    exact C.smul_mem _ hz
  have fin : C.FG := by
    unfold C
    rw [smul_span]
    exact fg_span fg.smul_set
  apply not_surj hp d fin mem
  change (p : ℤ)^b • span ℤ S ≤ (p : ℤ) • C
  rw [smul_span]
  apply span_le.mpr
  rw [Set.smul_set_subset_iff]
  intro z hz
  simpa only [C,SetLike.mem_coe,pow_succ',mul_smul] using h z hz

theorem gcd_power (hp : p.Prime) {a : ℤ} (nz : a ≠ 0) (lt : a.natAbs < 2^(b+1)) :
    (↑(a.gcd ((p : ℤ)^(b+1))) : ℤ) ∣ (p : ℤ)^b := by
  have dv := Int.gcd_dvd_right a ((p : ℤ)^(b+1))
  rw [← Nat.cast_pow,Int.ofNat_dvd] at dv
  obtain ⟨k,le,eq⟩ := (Nat.dvd_prime_pow hp).mp dv
  rw [Nat.cast_pow] at eq
  have left := Int.natCast_dvd.mp (Int.gcd_dvd_left a ((p : ℤ)^(b+1)))
  rw [eq] at left
  have sm := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) left).trans_lt
    (lt.trans_le (Nat.pow_le_pow_left hp.two_le (b+1)))
  have l : k ≤ b := by
    by_contra! no
    rw [show k = b+1 by omega] at sm
    exact (lt_irrefl _ sm)
  rw [eq,Nat.cast_pow]
  exact pow_dvd_pow _ l

theorem digit (hp : p.Prime) (d : p ∣ addOrderOf y) (fg : S.Finite)
    (hy : y ∈ (p : ℤ)^(b+1) • span ℤ S) :
    ∃ x ∈ S, ∀ a : ℤ, a ≠ 0 → a.natAbs < 2^(b+1) →
      a • x ∉ (p : ℤ)^(b+1) • span ℤ S := by
  obtain ⟨x,hx,out⟩ := first_power hp d fg hy
  refine ⟨x,hx,?_⟩
  intro a ne lt ha
  obtain ⟨z,hz⟩ := gcd_power hp ne lt
  let N := (p : ℤ)^(b+1) • span ℤ S
  have h : (p : ℤ)^(b+1) • x ∈ N :=
    smul_mem_pointwise_smul _ _ _ (subset_span hx)
  apply out
  rw [hz,mul_comm,mul_smul]
  apply N.smul_mem
  rw [Int.gcd_eq_gcd_ab,add_smul,mul_comm a,mul_comm ((p : ℤ)^(b+1)),mul_smul,mul_smul]
  exact N.add_mem (N.smul_mem _ ha) (N.smul_mem _ h)

end BGT.Digits
