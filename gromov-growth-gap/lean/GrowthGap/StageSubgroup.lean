module
public import GrowthGap.StageBracket

/-! Take a finite-index subgroup and control the rotations of the
conjugates of its generators. The coloring uses the original alphabet
at this stage, before passing to the derived subgroup. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

set_option exponentiation.threshold 300000

variable {G : Type} [Group G] [DecidableEq G] {S T U : Finset G}
  {u D n j k : ℕ} {x y : G}

theorem spin_in (inc : T ⊆ U) : spin S T j ⊆ spin S U j := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_spin.mp hz
  exact mem_spin.mpr ⟨x,hx,y,inc hy,rfl⟩

theorem spin_product (s : Alphabet S) (inc : U ⊆ T^n) :
    spin S U j ⊆ (spin S T j)^n := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_spin.mp hz
  exact spin_conj_pow s hx (pow_subset_pow_left (spin_base s (i := 0)) (inc hy)) (by omega)

theorem spin_brackets (s : Alphabet S) :
    spin S (brackets T k) j ⊆ brackets (spin S T j) k := by
  intro w hw
  obtain ⟨v,hv,b,hb,rfl⟩ := mem_spin.mp hw
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := mem_brackets.mp hb
  refine mem_brackets.mpr ⟨_,mem_spin.mpr ⟨v,hv,x,hx,rfl⟩,_,mem_spin.mpr ⟨v,hv,y,hy,rfl⟩,
    _,spin_product s (Subset.refl (T^k)) (mem_spin.mpr ⟨v,hv,z,hz,rfl⟩),?_⟩
  unfold twist
  group

theorem Frame.tint (h : Frame u D) :
    (1000:ℝ)⁻¹ + 2*colors u*ambientError D + 2*span u*ambientError D ≤ 1/100 := by
  have small : 1000*tiny D 1 ≤ 1 := by
    have e := h.sized.tiny_gap (by decide : 0 < 1) (by linarith only [h.rlarge] : 1000 ≤ (D:ℝ))
    simpa [tiny] using e
  have a : (colors u:ℝ) * ambientError D ≤ tiny D 1 :=
    h.sized.tiny_gap (by decide : 1 < 8000) (by exact_mod_cast h.colors_le)
  have b : (span u:ℝ) * ambientError D ≤ tiny D 1 :=
    h.sized.tiny_gap (by decide : 1 < 8000) (by exact_mod_cast h.span_small)
  linarith only [a,b,small]

namespace MixedDetector
variable (M : MixedDetector S (relativePlan u) D)

theorem spin_tint (inB : T ⊆ M.B) (hx : x ∈ T^(2*colors u)) (hy : y ∈ S^(span u))
    (near : M.Z.Near x ((1000:ℝ)⁻¹+2*colors u*ambientError D)) :
    M.Z.Near (y*x*y⁻¹) (1/100) := by
  have e := M.frame.span_small
  have c := M.frame.colors_le
  have r := M.slack
  have l := M.h.radius_pow (by decide : 2 ≤ 1000000)
  have a : x ∈ M.P.dom^(2*colors u) := pow_subset_pow_left (inB.trans M.active) hx
  have b : y⁻¹ ∈ M.P.dom^(span u) := pow_subset_pow_left M.base (inv_power M.s.inv hy)
  rw [mul_assoc]
  have z := M.Z.near_conj (by omega : span u ≤ (relativePlan u).window D)
    (M.O.pad a (by omega : 2*colors u ≤ (relativePlan u).window D)) b
    (mem_power_le M.O.unit a b (by omega)) near
    (by have p := M.Z.ep; positivity)
  rw [inv_inv] at z
  exact M.Z.near_mono z M.frame.tint

theorem subgroup (t : Alphabet T) (inB : T ⊆ M.B) :
    ∃ U ⊆ T^(2*colors u), Alphabet U ∧ Covers (gen U) (gen T) ∧
      ∀ w ∈ spin S U (span u), M.Z.Near w (1/100) := by
  obtain ⟨β,j,f,cap,close⟩ := M.Z.coloring (pow_pos M.frame.up _)
    (M.frame.colors_le.trans (by simpa using M.h.radius_pow (by decide : 1 ≤ 1000000)))
  let k := colors u
  let U := (T^(2*k)).filter (fun t => ∃ x ∈ T^k, ∃ y ∈ T^k, f x = f y ∧ x⁻¹*y = t)
  have pair (x : G) (hx : x ∈ T^k) (y : G) (hy : y ∈ T^k) (e : f x = f y) :
      x⁻¹*y ∈ U := mem_filter.mpr ⟨mem_power_le t.unit (inv_power t.inv hx) hy (by omega),
        x,hx,y,hy,e,rfl⟩
  refine ⟨U,filter_subset _ _,⟨?_,?_⟩,
    colored_cover t f (cap.trans M.frame.palette) (fun x hx y hy e => letter (pair x hx y hy e)),?_⟩
  · simpa only [inv_mul_cancel] using pair 1 (one_mem_pow t.unit) 1 (one_mem_pow t.unit) rfl
  · intro w hw
    obtain ⟨x,hx,y,hy,e,rfl⟩ := (mem_filter.mp hw).2
    rw [mul_inv_rev,inv_inv]
    exact pair _ hy _ hx e.symm
  intro w hw
  obtain ⟨z,hz,g,hg,rfl⟩ := mem_spin.mp hw
  obtain ⟨h,x,hx,y,hy,e,rfl⟩ := mem_filter.mp hg
  exact M.spin_tint inB h hz (close _ (pow_subset_pow_left (inB.trans M.active) hx)
    _ (pow_subset_pow_left (inB.trans M.active) hy) e)

end MixedDetector
end BGT.Gap
