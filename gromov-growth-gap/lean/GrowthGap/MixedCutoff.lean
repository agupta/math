module
public import GrowthGap.MixedWindow

/-! A unit vector supported on a doubling ball with small displacements.
There is no lower bound on the mass of any individual generator here. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {r V k : ℕ} {S : Finset G}

theorem depth_exists (S : Finset G) (V : ℕ) (g : G) : ∃ n : ℕ, g ∈ S^n ∨ n = 2*V :=
  ⟨_,Or.inr rfl⟩

def depth (S : Finset G) (V : ℕ) (g : G) := Nat.find (depth_exists S V g)

theorem depth_cap (S : Finset G) (V : ℕ) (g : G) : depth S V g ≤ 2*V :=
  Nat.find_min' _ (Or.inr rfl)

theorem depth_le {x : G} (hx : x ∈ S^k) (V : ℕ) : depth S V x ≤ k :=
  Nat.find_min' _ (Or.inl hx)

theorem depth_mem {x : G} (h : depth S V x ≠ 2*V) : x ∈ S^(depth S V x) :=
  (Nat.find_spec (depth_exists S V x)).resolve_right h

def tent (S : Finset G) (V : ℕ) (g : G) : ℝ := ((2*V:ℕ):ℝ) - depth S V g

theorem tent_nn (S : Finset G) (V : ℕ) (g : G) : 0 ≤ tent S V g :=
  sub_nonneg.mpr (by exact_mod_cast depth_cap S V g)

theorem tent_big {x : G} (hx : x ∈ S^V) : (V:ℝ) ≤ tent S V x := by
  have p := Nat.cast_le (α := ℝ) |>.mpr (depth_le hx V)
  unfold tent
  push_cast
  linarith

theorem tent_support (s : Alphabet S) {x : G} (h : tent S V x ≠ 0) : x ∈ S^(2*V) :=
  s.pad (depth_mem (fun e => h (by rw [tent,e,sub_self]))) (depth_cap S V x)

theorem tent_lower {g x : G} (hg : g ∈ S^k) :
    tent S V x - tent S V (g*x) ≤ k := by
  have t : depth S V (g*x) ≤ k + depth S V x := by
    by_cases h : depth S V x = 2*V
    · exact (depth_cap _ _ _).trans (by omega)
    exact depth_le (mem_power hg (depth_mem h)) _
  have p := Nat.cast_le (α := ℝ) |>.mpr t
  rw [Nat.cast_add] at p
  unfold tent
  linarith

namespace Window
variable (W : Window P ι r)

def patch (S : Finset G) (V : ℕ) := univ.filter (fun i => W.loc i ∈ S^V)
def cutoff (S : Finset G) (V : ℕ) := fun i => tent S V (W.loc i)

theorem patch_card (S : Finset G) (V : ℕ) :
    (W.patch S V).card ≤ (S^V).card := by
  rw [← card_image_of_injective _ W.inj]
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

theorem patch_lower (sub : S ⊆ P.dom) (room : V ≤ 8*r) :
    (S^V).card ≤ (W.patch S V).card := by
  rw [← card_image_of_injective _ W.inj]
  apply card_le_card
  intro x hx
  have hx' : x ∈ P.dom^(8*r) := pow_subset_pow_right W.unit room (pow_subset_pow_left sub hx)
  have e := W.exact_move _ hx' W.center (by rw [W.center_eq]; exact one_mem_pow W.unit)
  rw [W.center_eq,mul_one] at e
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hx⟩,e⟩

theorem cutoff_size (sub : S ⊆ P.dom) (room : V ≤ 8*r) :
    ((S^V).card:ℝ)*(V:ℝ)^2 ≤ len (W.cutoff S V)^2 := by
  rw [len_sq,normSq]
  have p : ((S^V).card:ℝ) ≤ (W.patch S V).card := by exact_mod_cast W.patch_lower sub room
  apply (mul_le_mul_of_nonneg_right p (sq_nonneg _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum (g := fun i => W.cutoff S V i ^ 2)
    (fun i hi => pow_le_pow_left₀ (by positivity) (tent_big (mem_filter.mp hi).2) 2)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem cutoff_support (s : Alphabet S) (sub : S ⊆ P.dom) (V : ℕ) :
    W.Supported (2*V) (W.cutoff S V) :=
  fun _ ne => pow_subset_pow_left sub (tent_support s ne)

theorem cutoff_lip (s : Alphabet S) (sub : S ⊆ P.dom) (room : 2*V ≤ r)
    {g : G} (hg : g ∈ P.dom) (gk : g ∈ S^k) (i : ι) :
    |W.jump (W.cutoff S V) g i| ≤ k := by
  let j := (W.act g).symm i
  have supp := W.cutoff_support s sub V
  have p := W.pos
  have eq (h : W.cutoff S V j ≠ 0 ∨ W.cutoff S V i ≠ 0) : W.loc i = g*W.loc j := by
    rcases h with a|a
    · have e := W.exact_move g (W.letter hg (by omega)) j (W.larger supp (by omega) _ a)
      simpa only [j,Equiv.apply_symm_apply] using e
    have inv := W.exact_move g⁻¹ (W.letter (W.inv _ hg) (by omega)) i
      (W.larger supp (by omega) _ a)
    have h' : W.loc (W.act g⁻¹ i) ∈ P.dom^(8*r) := by
      rw [inv]
      exact mem_power_le W.unit (W.letter (W.inv _ hg) (by decide : 0 < 1))
        (supp _ a) (by omega)
    have a' : W.act g (W.act g⁻¹ i) = i := W.inj (by
      rw [W.exact_move g (W.letter hg (by omega)) _ h',inv,mul_inv_cancel_left])
    rw [show j = W.act g⁻¹ i from (W.act g).symm_apply_eq.mpr a'.symm,inv,mul_inv_cancel_left]
  rw [Moves.jump,Pi.sub_apply,Moves.move,Local.Paths.shift_apply]
  by_cases a : W.cutoff S V j ≠ 0 ∨ W.cutoff S V i ≠ 0
  · have e := eq a
    apply abs_sub_le_iff.mpr
    change tent S V (W.loc j) - tent S V (W.loc i) ≤ _ ∧
      tent S V (W.loc i) - tent S V (W.loc j) ≤ _
    exact ⟨by rw [e]; exact tent_lower gk,by
      have b := tent_lower (V := V) (x := W.loc i) (inv_power s.inv gk)
      rw [e,inv_mul_cancel_left] at b; rwa [e]⟩
  push Not at a
  change |W.cutoff S V j - W.cutoff S V i| ≤ _
  simp [a.1,a.2]

theorem cutoff_jump (s : Alphabet S) (sub : S ⊆ P.dom) (room : 2*V ≤ r)
    {g : G} (hg : g ∈ P.dom) (gk : g ∈ S^k) :
    len (W.jump (W.cutoff S V) g)^2 ≤ 2*((S^(2*V)).card:ℝ)*(k:ℝ)^2 := by
  let A := W.patch S (2*V)
  let B := A ∪ A.image (W.act g)
  have size : B.card ≤ 2*(S^(2*V)).card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (W.patch_card _ _)
      (card_image_le.trans (W.patch_card _ _)))
  rw [len_sq,normSq,← sum_subset (subset_univ B) (by
    intro i _ hi
    suffices h : W.jump (W.cutoff S V) g i = 0 by rw [h]; norm_num
    rw [Moves.jump,Pi.sub_apply,Moves.move,Local.Paths.shift_apply]
    have m (j) (ne : W.cutoff S V j ≠ 0) : j ∈ A :=
      mem_filter.mpr ⟨mem_univ _,tent_support s ne⟩
    have z : W.cutoff S V i = 0 := by_contra (fun e => hi (mem_union_left _ (m i e)))
    rw [z,sub_zero]
    exact by_contra (fun e => hi (mem_union_right _ (mem_image.mpr
      ⟨_,m _ e,(W.act g).apply_symm_apply i⟩))))]
  apply (sum_le_sum (s := B) (fun i _ =>
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _)
      (W.cutoff_lip s sub room hg gk i) 2))).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (sq_nonneg _)

end Window
end BGT.Walks
