module
public import GrowthGap.ShortNormal
public import GrowthGap.RotationPower

/-! A short normal subgroup with small rotations. The cost of the
operator net enters the volume budget at a smaller induction parameter.
Only the cyclic net enters its order budget. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Walks Classical
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S T : Finset G} {P : Law G} {N D k b R L o w : ℕ} {A δ ε : ℝ} {O : Orbit P ι N A δ}

def Reps (S : Finset G) (H : Subgroup G) (R : ℕ) : Prop :=
  ∀ T : Finset G, Alphabet T → gen T ≤ gen S → ShortCover (T^R) (gen T ⊓ H) (gen T)

theorem Reps.base {H : Subgroup G} (c : Reps S H R) (s : Alphabet S) (le : H ≤ gen S) :
    ShortCover (S^R) H (gen S) := by
  simpa only [inf_eq_right.mpr le] using c S s le_rfl

theorem short_rotation (Z : Slice O D ε) (s : Alphabet S) (sub : S ⊆ P.dom)
    (ih : ShortDiameter R L o w) (lr : L ≤ R) (rank : 16*Z.Q.rank^2 < w)
    (orders : 2^(16*Z.Q.rank) ≤ o) (pair : 2*R ≤ b) (powers : R*o ≤ b)
    (kb : k ≤ b) (room : 2*b ≤ N) (small : b*ε ≤ 1/1000)
    (cap : (S^((2*k+b)*k+b)).card < 2^k) :
    ∃ X ⊆ S^(2*k+b), Alphabet X ∧ gen S ≤ (Subgroup.normalizer (gen X)) ∧
      Reps S (gen X) R ∧ ∀ x ∈ X, Z.Near x (1/50) := by
  let T := (S^b).filter (fun x => Z.Near x (1/100))
  have inc : T ⊆ S^b := filter_subset _ _
  have incl (n : ℕ) : S^n ⊆ P.dom^n := pow_subset_pow_left sub
  have t : Alphabet T := by
    refine ⟨mem_filter.mpr ⟨one_mem_pow s.unit,Z.near_mono Z.near_one (by norm_num)⟩,?_⟩
    intro x hx
    obtain ⟨u,n⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨inv_power s.inv u,Z.near_inv (O.pad (incl _ u) (by omega)) n⟩
  let X := spin S T k
  let H := gen X
  have norm : gen S ≤ (Subgroup.normalizer H) := short_normal s t inc cap
  refine ⟨X,spin_sub s inc k,spin_alpha s t k,norm,?_,?_⟩
  · obtain ⟨F,group,q,f⟩ := quotient_on norm
    have low : (R:ℝ)*ε ≤ 1/1000 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : R ≤ b)) Z.ep).trans small
    have volume : ((S^R).image q).card < 2^w := by
      refine lt_of_le_of_lt (Z.compressed_card (by omega : R ≤ N) (incl R) low q ?_)
        (Nat.pow_lt_pow_right (by decide) rank)
      intro x hx y hy near
      apply (f.eq _ (word hx) _ (word hy)).mpr
      exact letter (spin_base s (mem_filter.mpr
        ⟨mem_power_le s.unit (inv_power s.inv hx) hy (by omega),near⟩ : x⁻¹*y ∈ T))
    have torsion : ShortOrders ((S^R).image q) o := by
      intro g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      have lim : (R:ℝ)*o*ε ≤ 1/1000 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast powers : (R:ℝ)*o ≤ b) Z.ep).trans small
      obtain ⟨p,hp,le,n⟩ := Z.near_power (incl R hx) (by omega) (by omega) lim orders
      refine ⟨p,hp,le,?_⟩
      rw [← f.pow (word hx),(f.kernel ((gen S).pow_mem (word hx) _))]
      have word' := s.pad (repeated hx p) ((Nat.mul_le_mul_left R le).trans powers)
      exact letter (spin_base s (mem_filter.mpr ⟨word',n⟩ : x^p ∈ T))
    exact fun _ a h => f.short_for_subgroups s le_rfl ih volume torsion lr a h
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_spin.mp hx
  have yn := inv_power O.inv (incl _ hy)
  have zn := incl _ (inc hz)
  have n := Z.near_conj (by omega : k ≤ N) (O.pad zn (by omega)) yn
    (mem_power_le O.unit zn yn (by omega)) (mem_filter.mp hz).2 (by norm_num)
  rw [inv_inv,← mul_assoc] at n
  apply Z.near_mono n
  linarith only [small,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kb : (k:ℝ) ≤ b) Z.ep]

end BGT.Gap
