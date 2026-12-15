module
public import EffectiveBGT.StepBox
public import EffectiveBGT.StepCost

/-! The class bound uses the original short cover and holds together
with the quasipolynomial size, covering and rank estimates. -/

@[expose] public noncomputable section
namespace BGT.Root
open Layers Finset Local Local.Chart

set_option exponentiation.threshold 80000000
set_option maxRecDepth 8192

variable {G : Type} {L : Local G} {K : Local.Budget} {A X : Finset G} {u : ℕ}

theorem cube_count (size : (X.card:ℝ) ≤ K.base) : X.card ≤ param K :=
  (Nat.cast_le.mp (size.trans (Nat.le_ceil _))).trans (le_max_right _ _)

theorem window_step (h : L.Covered K A) (lo : 2^32 ≤ u) (lim : param K ≤ 2^u)
    (cube : (X : Set G) ⊆ L.power A 3) (cov : L.pair A A ⊆ L.pair X A)
    (card : X.card ≤ param K) :
    ∃ (P : Finset G) (r s : ℕ), P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      (∀ W : Finset G, (W : Set G) ⊆ L.power A 72 → W.card ≤ 2^(u^69360001)*P.card) ∧
      (∃ Y ⊆ A, Y.card ≤ 2^(u^69360001) ∧ (A : Set G) ⊆ L.pair Y P) ∧
      r ≤ u^11560000 ∧ s ≤ r ∧ 2^s ≤ 4*(param K)^7 ∧ StepWide L P r s ((4:ℝ)^r) := by
  classical
  let : Fintype (Window L A) := (finite_window h).fintype
  have C := scales lo
  obtain ⟨Z⟩ := C.rich h lim
  obtain ⟨P,r,s,ne,sub,sz,⟨Y,ys,yc,cover⟩,hr,sr,cls,wide⟩ := Z.stepBox cube cov card lim
  have et := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (quasi_cost C.first).1
  have b := class_cost lo et
  refine ⟨P,r,s,ne,sub,?_,⟨Y,ys,yc.trans (Nat.pow_le_pow_right (by decide) b),cover⟩,
    hr.trans et,sr,cls,?_⟩
  · intro W hw
    exact (window_lower hw).trans (sz.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) b)))
  simpa only [normalC,factor,Nat.cast_pow,Nat.cast_ofNat] using wide

end BGT.Root
