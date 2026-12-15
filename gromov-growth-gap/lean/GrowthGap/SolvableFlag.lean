module
public import GrowthGap.SolvableSpace

/-! The two outer actions use the induction hypothesis. The middle action
need only satisfy the irreducible bound in its own dimension. -/

@[expose] public noncomputable section
namespace BGT.LinearLength
open Subgroup Module Classical

variable {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {ρ : Representation K G V} {n : ℕ}

theorem upper_small {W : Submodule K V} (s : Stable ρ W)
    (max : ∀ Z : Submodule K V, Stable ρ Z → W < Z → finrank K V < 2*finrank K Z)
    {Y : Submodule K (V ⧸ W)} (t : Stable s.factor Y) (ne : Y ≠ ⊥) :
    2 * finrank K ((V ⧸ W) ⧸ Y) ≤ finrank K V := by
  let Z := Y.comap W.mkQ
  have stable : Stable ρ Z := by
    intro g x hx
    change W.mkQ (ρ g x) ∈ Y
    rw [← s.factor_mk]
    exact t g hx
  have lt : W < Z := by
    refine ⟨?_,?_⟩
    · intro x hx
      change W.mkQ x ∈ Y
      rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero W).mpr hx]
      exact Y.zero_mem
    intro le
    apply ne
    apply le_bot_iff.mp
    intro y hy
    obtain ⟨x,rfl⟩ := W.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero W).mpr (le hy)
  have size := max Z stable lt
  have eq := LinearMap.finrank_range_add_finrank_ker (Y.mkQ.comp W.mkQ)
  rw [LinearMap.range_eq_top_of_surjective (Y.mkQ.comp W.mkQ)
    (Y.mkQ_surjective.comp W.mkQ_surjective),
    finrank_top,LinearMap.ker_comp,Submodule.ker_mkQ] at eq
  unfold Z at size
  omega

theorem Smaller.mono (h : Smaller n) {k : ℕ} (le : k ≤ n) : Smaller k :=
  fun τ lt => h τ (lt.trans_le le)

theorem Smaller.half (h : Smaller n) (two : 2 ≤ n) [Finite G] [Group.IsSolvable G]
    (τ : Representation K G V) (size : 2*finrank K V ≤ n) :
    Subgroup.derivedSeries G (cost n - 2) ≤ τ.ker := by
  have b := cost_double two size
  exact (Subgroup.derivedSeries_antitone G (by omega : cost (finrank K V) ≤ cost n - 2)).trans
    (h τ (by omega))

def Middle (G K : Type) [Group G] [Field K] (n : ℕ) : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (τ : Representation K G U), finrank K U ≤ n → SimpleSpace τ →
    Subgroup.derivedSeries G (cost (finrank K U) - 2) ≤ τ.ker

theorem flag [Finite G] [Group.IsSolvable G] (ρ : Representation K G V)
    (sm : Smaller (finrank K V)) (mid : Middle G K (finrank K V)) :
    Subgroup.derivedSeries G (cost (finrank K V)) ≤ ρ.ker := by
  by_cases two : 2 ≤ finrank K V
  case neg =>
    apply (Subgroup.derivedSeries_antitone G (Nat.sub_le _ 2)).trans
    apply mid ρ le_rfl
    intro W _ nz
    by_contra no
    have low := Submodule.finrank_eq_zero.not.mpr nz
    have high := Submodule.finrank_lt no
    omega
  obtain ⟨W,s,le,max⟩ := half_space ρ
  have size := W.finrank_quotient_add_finrank
  obtain ⟨Y,t,nz,simple⟩ := simple_subspace s.factor (by omega)
  have small := upper_small s max t nz
  have dim := Y.finrank_le.trans (show finrank K (V ⧸ W) ≤ finrank K V by omega)
  let i := cost (finrank K V)-2
  have step : Subgroup.derivedSeries G (i+1) ≤ s.factor.ker :=
    t.bound ((Subgroup.derivedSeries_antitone G (Nat.sub_le_sub_right (cost_mono dim) _)).trans
      (mid _ dim simple)) (sm.half two _ small)
  have done := s.bound ((Subgroup.derivedSeries_antitone G (Nat.le_succ i)).trans
    (sm.half two _ le)) step
  exact (Subgroup.derivedSeries_antitone G (by unfold i cost; omega : i+1+1 ≤ cost (finrank K V))).trans done

end BGT.LinearLength
