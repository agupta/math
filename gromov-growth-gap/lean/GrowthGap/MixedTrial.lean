module
public import GrowthGap.MixedCutoff

/-! Initial data for the optimization over the choice of active generators. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P Q : Law G} {r V k m n : ℕ} {S T : Finset G} {τ ρ : ℝ}

namespace Window
variable (W : Window P ι r)

theorem disjoint (s : Alphabet S) (sub : S ⊆ P.dom) (room : 2*V ≤ r)
    {x : G} (hx : x ∈ P.dom^(8*r)) (out : x ∉ S^(4*V))
    {v : ι → ℝ} (supp : ∀ i, v i ≠ 0 → W.loc i ∈ S^(2*V)) (norm : len v = 1) :
    1 ≤ len (W.jump v x) := by
  have dot : W.move x v ⬝ᵥ v = 0 := by
    apply sum_eq_zero
    intro i _
    rw [Moves.move,Local.Paths.shift_apply]
    by_cases h : v i = 0
    · exact mul_eq_zero_of_right _ h
    apply mul_eq_zero_of_left
    by_contra a
    have e := W.exact_move _ hx _ (pow_subset_pow_right W.unit (by omega : 2*V ≤ 8*r)
      (pow_subset_pow_left sub (supp _ a)))
    rw [Equiv.apply_symm_apply] at e
    apply out
    have b := mem_power_le s.unit (supp _ h) (inv_power s.inv (supp _ a))
      (by omega : 2*V+2*V ≤ 4*V)
    rwa [e,mul_inv_cancel_right] at b
  rw [Moves.jump]
  apply le_of_sq_le_sq _ (len_nn _)
  rw [len_sub_sq,W.move_len,dot,norm]
  norm_num

theorem jump_approx (x : G) (v f : ι → ℝ) :
    len (W.jump v x) ≤ len (W.jump f x) + 2*len (f-v) := by
  have e : W.jump v x = W.jump f x - (W.move x (f-v) - (f-v)) := by
    simp only [Moves.jump,Moves.move,mulVec_sub]
    abel
  rw [e,two_mul]
  exact (len_sub _ _).trans (add_le_add (le_refl _)
    ((len_sub _ _).trans (add_le_add (W.move_len _ _).le (le_refl _))))

end Window

def speed (i : ℕ) : ℝ := 2^i

theorem speed_ge (i : ℕ) : 1 ≤ speed i := one_le_pow₀ (by norm_num)
theorem speed_pos (i : ℕ) : 0 < speed i := zero_lt_one.trans_le (speed_ge _)
theorem speed_mono {i m : ℕ} (h : i ≤ m) : speed i ≤ speed m :=
  pow_le_pow_right₀ (by norm_num) h
theorem speed_succ (i : ℕ) : speed (i+1) = 2*speed i := pow_succ' _ _

/-- The window and the complementary law Q are fixed throughout the variation.
The distribution of active letters from T and their relative weight will vary. -/
structure Trial (W : Window P ι r) (Q : Law G) (T : Finset G) (m n : ℕ) (τ ρ : ℝ) where
  dom : P.dom = T ∪ Q.dom
  sym : Q.Symm
  alpha : Alphabet T
  tp : 1 ≤ τ
  rp : 0 < ρ
  small : ρ ≤ 1
  budget : 2*(τ*(speed m^2+1)) ≤ n*ρ
  room : n ≤ r
  v : ι → ℝ
  unit : len v = 1
  support : W.Supported (r-n) v
  base : ∀ g ∈ P.dom, 2*τ*len (W.jump v g)^2 ≤ ρ
  far : ∃ j : ℕ, 100*(j:ℝ) ≤ Real.sqrt τ * speed m ∧ j ≤ 4*r ∧ ∃ x ∈ T^j, 1 ≤ len (W.jump v x)

namespace Window
variable (W : Window P ι r)

/-- Height on an inner ball, allowing an additive gap to the outer radius. -/
theorem cutoff_height {a b : ℕ} (sub : S ⊆ P.dom) (room : a ≤ 8*r)
    (gap : a+b ≤ 2*V) : ((S^a).card:ℝ)*(b:ℝ)^2 ≤ len (W.cutoff S V)^2 := by
  rw [len_sq,normSq]
  have p : ((S^a).card:ℝ) ≤ (W.patch S a).card := by exact_mod_cast W.patch_lower sub room
  apply (mul_le_mul_of_nonneg_right p (sq_nonneg _)).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (g := fun i => W.cutoff S V i ^ 2) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
  intro i hi
  apply pow_le_pow_left₀ (by positivity)
  rw [cutoff,tent,le_sub_iff_add_le,add_comm]
  exact_mod_cast (Nat.add_le_add_right (depth_le (mem_filter.mp hi).2 V) b).trans gap

/-- The factor √τ in the last test is needed for very large escape radii. -/
theorem trial_at {a b : ℕ} (s : Alphabet S) (t : Alphabet T) (sub : S ⊆ P.dom)
    (dom : P.dom = T ∪ Q.dom) (sym : Q.Symm) (short : P.dom ⊆ S^k)
    (pos : 0 < b) (gap : a+b ≤ 2*V) (room : 2*V+n ≤ r)
    {K : ℕ} (db : (S^(2*V)).card ≤ K*(S^a).card)
    (tp : 1 ≤ τ) (rp : 0 < ρ) (small : ρ ≤ 1)
    (budget : 2*(τ*(speed m^2+1)) ≤ n*ρ)
    (amount : 4*τ*K*(k:ℝ)^2 ≤ ρ*(b:ℝ)^2)
    {j : ℕ} (js : 100*(j:ℝ) ≤ Real.sqrt τ * speed m) (jr : j ≤ 4*r)
    {x : G} (hx : x ∈ T^j) (out : x ∉ S^(4*V)) :
    Nonempty (Trial W Q T m n τ ρ) := by
  let f := W.cutoff S V
  have size := W.cutoff_height sub (by omega) gap
  have card : 0 < (S^a).card := card_pos.mpr ⟨_,one_mem_pow s.unit⟩
  have p : 0 < len f := by
    have a : 0 < len f ^ 2 := lt_of_lt_of_le (by positivity) size
    exact (len_nn _).lt_of_ne (by intro h; rw [← h] at a; norm_num at a)
  have norm : len (direction f) = 1 := by
    rw [direction,len_scale _ (by positivity),inv_mul_cancel₀ p.ne']
  have hs : ∀ i, direction f i ≠ 0 → W.loc i ∈ S^(2*V) := by
    intro i a
    exact tent_support s (show f i ≠ 0 from fun e => a (by simp [direction,e]))
  refine ⟨⟨dom,sym,t,tp,rp,small,budget,by omega,direction f,norm,?_,?_,?_⟩⟩
  · exact fun i hi => pow_subset_pow_right W.unit (by omega : 2*V ≤ r-n)
      (pow_subset_pow_left sub (hs i hi))
  · intro g hg
    have tp' : 0 < τ := zero_lt_one.trans_le tp
    have e : W.jump (direction f) g = (len f)⁻¹ • W.jump f g := by
      rw [direction,Moves.jump,Moves.move,mulVec_smul,Moves.jump,Moves.move,smul_sub]
    rw [e,len_scale _ (by positivity),mul_pow,inv_pow,mul_comm ((len f)^2)⁻¹,← mul_assoc,
      ← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have vol : ((S^(2*V)).card:ℝ) ≤ K*((S^a).card:ℝ) := by exact_mod_cast db
    calc
      _ ≤ 2*τ*(2*(K*((S^a).card:ℝ))*(k:ℝ)^2) := mul_le_mul_of_nonneg_left
        ((W.cutoff_jump s sub (by omega) hg (short hg)).trans
          (by gcongr)) (by positivity)
      _ = 4*τ*K*(k:ℝ)^2*(S^a).card := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right amount (by positivity)).trans (by
        rw [mul_assoc,mul_comm ((b:ℝ)^2)]
        exact mul_le_mul_of_nonneg_left size rp.le)
  · have tx : T ⊆ P.dom := dom.symm ▸ subset_union_left
    exact ⟨j,js,jr,x,hx,W.disjoint s sub (by omega) (pow_subset_pow_right W.unit
      (by omega : j ≤ 8*r) (pow_subset_pow_left tx hx)) out hs norm⟩

theorem trial (s : Alphabet S) (t : Alphabet T) (sub : S ⊆ P.dom)
    (dom : P.dom = T ∪ Q.dom) (sym : Q.Symm) (short : P.dom ⊆ S^k)
    (pos : 0 < V) (room : 2*V+n ≤ r)
    {K : ℕ} (db : (S^(2*V)).card ≤ K*(S^V).card)
    (tp : 1 ≤ τ) (rp : 0 < ρ) (small : ρ ≤ 1)
    (budget : 2*(τ*(speed m^2+1)) ≤ n*ρ)
    (amount : 4*τ*K*(k:ℝ)^2 ≤ ρ*(V:ℝ)^2)
    {j : ℕ} (js : 100*(j:ℝ) ≤ speed m) (jr : j ≤ 4*r)
    {x : G} (hx : x ∈ T^j) (out : x ∉ S^(4*V)) :
    Nonempty (Trial W Q T m n τ ρ) := by
  have sp := speed_pos m
  exact W.trial_at s t sub dom sym short pos (by omega : V+V ≤ 2*V) room db tp rp small
    budget amount (js.trans (le_mul_of_one_le_left sp.le (Real.one_le_sqrt.mpr tp))) jr hx out

end Window
end BGT.Walks
