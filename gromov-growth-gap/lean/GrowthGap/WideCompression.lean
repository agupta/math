module
public import GrowthGap.WideScale

/-! A contained set of products gives a compressed conjugator.
The cost of translation increases both parameters of the slab
additively. It is independent of the current number of factors. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S T : Finset G}
  {D n i j l a p q m r : ℕ} {x y g : G}

set_option maxRecDepth 8192
set_option exponentiation.threshold 1000000000

theorem spin_letter (s : Alphabet S) (t : Alphabet T)
    (hx : x ∈ spin S T j ∪ S^2) (hy : y ∈ (spin S T j)^m) :
    x⁻¹*y*x ∈ (spin S T (j+2))^(m+2) := by
  rcases mem_union.mp hx with e|e
  · have u := spin_alpha s t j
    apply spin_pow s t (by omega : j ≤ j+2) (by omega : 1+m+1 ≤ m+2)
    exact mem_power (mem_power (in_power u.unit (u.inv _ e) (by decide)) hy)
      (in_power u.unit e (by decide))
  apply (spin_alpha s t (j+2)).pad _ (by omega : m ≤ m+2)
  simpa only [inv_inv] using spin_conj_pow s (inv_power s.inv e) hy (by omega : 2+j ≤ j+2)

theorem spin_word (s : Alphabet S) (t : Alphabet T)
    (hx : x ∈ (spin S T j ∪ S^2)^l) (hy : y ∈ (spin S T j)^m) :
    x⁻¹*y*x ∈ (spin S T (j+2*l))^(m+2*l) := by
  induction l generalizing x with
  | zero =>
    rw [pow_zero,mem_one] at hx
    simpa [hx]
  | succ l ih =>
    rw [pow_succ] at hx
    obtain ⟨z,hz,w,hw,rfl⟩ := mem_mul.mp hx
    have e : w ∈ spin S T (j+2*l) ∪ S^2 := mem_union.mpr ((mem_union.mp hw).imp_left
      (fun hw => spin_mono s (Nat.le_add_right _ _) hw))
    rw [show (z*w)⁻¹*y*(z*w) = w⁻¹*(z⁻¹*y*z)*w by group,Nat.mul_succ,← add_assoc,← add_assoc]
    exact spin_letter s t e (ih hz)

theorem slab_widen (s : Alphabet S) (t : Alphabet T) (le : i ≤ j) (pq : p ≤ q) :
    slab S T i r p ⊆ slab S T j r q := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hx
  obtain ⟨w,hw,z,hz,rfl⟩ := mem_mul.mp hu
  exact mul_mem_mul (mul_mem_mul (spin_pow s t le pq hw) hz) (spin_pow s t le pq hv)

theorem slab_short (s : Alphabet S) (t : Alphabet T)
    (hold : Holds S (spin S T (j+60)) D) (size : 2*60*p ≤ hide D)
    (hx : x ∈ (slab S T j 1 p)^60) :
    x ∈ (spin S T (j+60) ∪ S^2)^(4*wideHigh D + 60) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp (slab_product s t hx (by omega : 60*1+j ≤ j+60))
  rw [mul_one] at hv
  apply mem_power (hold ((spin_alpha s t _).pad hu size))
  exact pow_subset_pow_left (show S ⊆ spin S T (j+60) ∪ S^2 from
    fun _ e => mem_union_right _ (in_power s.unit e (by decide))) hv

theorem slab_move (s : Alphabet S) (t : Alphabet T)
    (hold : Holds S (spin S T (j+60)) D) (size : 2*60*p ≤ hide D)
    (use : m + 2*(4*wideHigh D+60) ≤ q) (offset : 60 + 2*(4*wideHigh D+60) ≤ q)
    (hg : g ∈ T) (hx : x ∈ (slab S T j 1 p)^60) (hy : y ∈ slab S T j 1 p) :
    x⁻¹*g^m*x*y ∈ slab S T (j+q) 1 (p+q) := by
  have pow : g^m ∈ (spin S T (j+60))^m := by
    simpa only [one_mul] using repeated (show g ∈ (spin S T (j+60))^1 by
      rw [pow_one]; exact spin_base s hg) m
  have e := spin_word s t (slab_short s t hold size hx) pow
  rw [add_comm p]
  exact slab_left s t (spin_pow s t (by omega : j+60+2*(4*wideHigh D+60) ≤ j+q) use e)
    (slab_widen s t (Nat.le_add_right _ _) le_rfl hy)

end BGT.Gap.Squared
