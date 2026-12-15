module
public import GrowthGap.LayerLinear
public import Mathlib.Tactic.Abel

/-! Commutators double the shift of a descending filtration. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup Module LinearLength
open scoped Pointwise commutatorElement

variable {G A : Type} [Group G] [AddCommGroup A] {m n i p d : ℕ}
  {ρ : Representation ℤ G A} {C : ℕ → Submodule ℤ A} {g h : G}

def Shift (ρ : Representation ℤ G A) (C : ℕ → Submodule ℤ A) (d : ℕ) (g : G) :=
  ∀ k, ∀ x ∈ C k, ρ g x - x ∈ C (k+d)

theorem Shift.mem (u : Shift ρ C d g) (down : Antitone C) {k : ℕ} {x : A}
    (hx : x ∈ C k) : ρ g x ∈ C k := by
  have t := (C k).add_mem (down (Nat.le_add_right k d) (u k x hx)) hx
  rwa [sub_add_cancel] at t

theorem Shift.mul (u : Shift ρ C d g) (v : Shift ρ C d h) (down : Antitone C) :
    Shift ρ C d (g*h) := by
  intro k x hx
  have t := (C (k+d)).add_mem (u k _ (v.mem down hx)) (v k x hx)
  rwa [map_mul,mul_apply_eq_comp,← sub_add_sub_cancel _ (ρ h x) x]

def shifts (ρ : Representation ℤ G A) (down : Antitone C) (d : ℕ) : Subgroup G where
  carrier := {g | Shift ρ C d g ∧ Shift ρ C d g⁻¹}
  one_mem' := by
    have e : Shift ρ C d 1 := by
      intro k x _
      rw [map_one,one_apply_eq_self,sub_self]
      exact (C _).zero_mem
    exact ⟨e,by rw [inv_one]; exact e⟩
  mul_mem' {g h} ug uh :=
    ⟨ug.1.mul uh.1 down,by rw [mul_inv_rev]; exact uh.2.mul ug.2 down⟩
  inv_mem' {g} ug := ⟨ug.2,by rw [inv_inv]; exact ug.1⟩

theorem shift_comm (down : Antitone C) (ug : g ∈ shifts ρ down d)
    (uh : h ∈ shifts ρ down d) : Shift ρ C (d+d) ⁅g,h⁆ := by
  intro k x hx
  let z := ρ g⁻¹ (ρ h⁻¹ x)
  have hz : z ∈ C k := ug.2.mem down (uh.2.mem down hx)
  have t := (C (k+d+d)).sub_mem (ug.1 (k+d) _ (uh.1 k z hz)) (uh.1 (k+d) _ (ug.1 k z hz))
  have dif : ρ g (ρ h z) - ρ h (ρ g z) ∈ C (k+d+d) := by
    rw [map_sub,map_sub] at t
    convert t using 1
    abel
  have can : ρ h (ρ g z) = x := by
    have cancel (t : G) (w : A) : ρ t (ρ t⁻¹ w) = w := by
      rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
    unfold z
    rw [cancel,cancel]
  rw [can] at dif
  rw [commutatorElement_def,← Nat.add_assoc]
  simp only [map_mul,mul_apply_eq_comp]
  exact dif

theorem shift_derived (down : Antitone C) (start : ∀ g ∈ Subgroup.derivedSeries G i, Shift ρ C 1 g)
    (j : ℕ) : Subgroup.derivedSeries G (i+j) ≤ shifts ρ down (2^j) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,pow_zero]
    exact fun g hg => ⟨start g hg,start _ ((Subgroup.derivedSeries G i).inv_mem hg)⟩
  | succ j ih =>
    rw [← Nat.add_assoc,Subgroup.derivedSeries_succ,pow_succ,mul_two]
    apply commutator_le.mpr
    intro g hg h hh
    exact ⟨shift_comm down (ih hg) (ih hh),
      by rw [commutatorElement_inv]; exact shift_comm down (ih hh) (ih hg)⟩

def powers (A : Type) [AddCommGroup A] (p : ℕ) (k : ℕ) :=
  (p : ℤ)^k • (⊤ : Submodule ℤ A)

theorem powers_down (A : Type) [AddCommGroup A] (p : ℕ) : Antitone (powers A p) := by
  apply antitone_nat_of_succ_le
  intro k x hx
  obtain ⟨y,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [pow_succ,mul_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ trivial

theorem congruence [Fact p.Prime] (ρ : Representation ℤ G A)
    (sol : Subgroup.derivedSeries G i ≤ ρ.ker)
    {F : Fin n → A} (full : Submodule.span ℤ (Set.range F) = ⊤) (le : n ≤ m)
    (j : ℕ) {g : G} (hg : g ∈ Subgroup.derivedSeries G (cost m+j)) (x : A) :
    ρ g x - x ∈ powers A p (2^j) := by
  have st : ∀ a ∈ Subgroup.derivedSeries G (cost m), Shift ρ (powers A p) 1 a := by
    intro a ha k y hy
    obtain ⟨z,_,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    rw [map_smul,← smul_sub]
    unfold powers
    rw [pow_succ,mul_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ (mod_prime ρ sol full le ha z)
  have base : x ∈ powers A p 0 := by rw [powers,pow_zero,one_smul]; trivial
  simpa only [zero_add] using (shift_derived (powers_down A p) st j hg).1 0 x base

end BGT.Layers
