module
public import GrowthGap.WalkRotation
public import GrowthGap.RelativeConjugates

/-! Quadratic accumulation of the change in squared displacement.
The conjugated word and its conjugate by a single letter are
measured on the same subspace. The error vectors transverse
to that subspace enter in pairs. -/

@[expose] public noncomputable section
namespace BGT.Walks.Slice
open Matrix Spectral Gap Finset
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {N d j : ℕ} {A δ ε c : ℝ} {O : Orbit P ι N A δ}
  {x y : G} {S T : Finset G}

variable (Z : Slice O d ε)

def NearSq (x : G) (c : ℝ) : Prop :=
  ∀ v, Z.Fixed v → len (O.U x *ᵥ v - v)^2 ≤ c * len v^2

theorem Near.sq {Z : Slice O d ε} (a : Z.Near x c) : Z.NearSq x (c^2) := by
  intro v hv
  rw [← mul_pow]
  exact pow_le_pow_left₀ (len_nn _) (a _ hv) _

theorem NearSq.near {Z : Slice O d ε} {a : ℝ} (t : Z.NearSq x c) (ap : 0 ≤ a)
    (le : c ≤ a^2) : Z.Near x a := by
  intro v hv
  apply le_of_sq_le_sq _ (mul_nonneg ap (len_nn _))
  rw [mul_pow]
  exact (t _ hv).trans (mul_le_mul_of_nonneg_right le (sq_nonneg _))

theorem off_dot (v w : ι → ℝ) : (Z.Q *ᵥ v) ⬝ᵥ (w-Z.Q *ᵥ w) = 0 := by
  have tr : Z.Qᵀ = Z.Q := by simpa [Matrix.star_eq_conjTranspose] using Z.st
  rw [dotProduct_sub,dotProduct_mulVec (Z.Q *ᵥ v),← mulVec_transpose,tr,mulVec_mulVec,Z.id,
    sub_self]

theorem off_bound (hn : 2 ≤ N) (hx : x ∈ P.dom^2) {v : ι → ℝ} (hv : Z.Fixed v)
    (w : ι → ℝ) :
    |(O.U x *ᵥ v) ⬝ᵥ (w-Z.Q *ᵥ w)| ≤ 2*ε*len v*len (w-Z.Q *ᵥ w) := by
  have z := dot_le (O.U x *ᵥ v - Z.Q *ᵥ O.U x *ᵥ v) (w-Z.Q *ᵥ w)
  rw [sub_dotProduct,Z.off_dot,sub_zero] at z
  exact z.trans (mul_le_mul_of_nonneg_right (by simpa using Z.leak hn hx hv) (len_nn _))

theorem off_cross (hn : 2 ≤ N) (hx : x ∈ P.dom^2) {v : ι → ℝ} (hv : Z.Fixed v)
    (w : ι → ℝ) :
    (O.U x *ᵥ v - v) ⬝ᵥ (O.U x *ᵥ (w-Z.Q *ᵥ w) - (w-Z.Q *ᵥ w)) ≤
      4*ε*len v*len (w-Z.Q *ᵥ w) := by
  have hi := inv_power O.inv hx
  have f := Z.valid_of_fixed hv
  have h := f.2 x (O.pad hx hn) x⁻¹ (O.pad hi hn)
  rw [mul_inv_cancel,f.1] at h
  let b := w-Z.Q *ᵥ w
  have e : v ⬝ᵥ O.U x *ᵥ b = (O.U x⁻¹ *ᵥ v) ⬝ᵥ b :=
    (congrArg (· ⬝ᵥ O.U x *ᵥ b) h).trans (moved_dot (O.act x) _ _)
  have a : (O.U x *ᵥ v) ⬝ᵥ (O.U x *ᵥ b) = v ⬝ᵥ b := moved_dot _ _ _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub v,a,e]
  unfold b
  have orth := Z.off_dot v w
  rw [show Z.Q *ᵥ v = v from hv] at orth
  linarith only [orth,(abs_le.mp (Z.off_bound hn hx hv w)).1,
    (abs_le.mp (Z.off_bound hn hi hv w)).1]

theorem off_sq (hn : 2 ≤ N) (hx : x ∈ P.dom^2) (near : Z.NearSq x c)
    (cp : 0 ≤ c) {w : ι → ℝ} (hb : len (w-Z.Q *ᵥ w) ≤ ε*len w) :
    len (O.U x *ᵥ w - w)^2 ≤ (c+12*ε^2)*len w^2 := by
  let v := Z.Q *ᵥ w
  let b := w-v
  have a := (near v (Z.fixed w)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (len_nn _) (Z.shrink w) 2) cp)
  have h : len (O.U x *ᵥ b - b) ≤ 2*(ε*len w) := by
    refine (len_sub _ _).trans ?_
    rw [O.isometry,two_mul]
    exact add_le_add hb hb
  have t := (Z.off_cross hn hx (Z.fixed w) w).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (Z.shrink w) (mul_nonneg (by norm_num) Z.ep)) hb
      (len_nn _) (mul_nonneg (mul_nonneg (by norm_num) Z.ep) (len_nn _)))
  have eq : O.U x *ᵥ w - w = (O.U x *ᵥ v - v) + (O.U x *ᵥ b - b) := by
    unfold b
    rw [mulVec_sub]
    abel
  rw [eq,len_add_sq]
  unfold b v at *
  linarith only [a,t,pow_le_pow_left₀ (len_nn _) h 2]



theorem squared_step (hn : 4 ≤ N) (hx : x ∈ P.dom^2) (hy : y ∈ P.dom)
    (near : Z.NearSq x c) (cp : 0 ≤ c) :
    Z.NearSq (y*x*y⁻¹) (c+12*ε^2) := by
  intro v hv
  have iy := in_power O.unit (O.inv y hy) (by decide : 0 < 1)
  have f := Z.valid_of_fixed hv
  have g : y⁻¹*(y*x*y⁻¹) = x*y⁻¹ := by group
  have h : y*x*y⁻¹ ∈ P.dom^N := by
    exact mem_power_le O.unit (mem_power (in_power O.unit hy (by decide : 0 < 1)) hx)
      iy (by omega)
  have r := f.2 y⁻¹ (O.pad iy (by omega)) _ h
  rw [g,f.2 _ (O.pad hx (by omega)) _ (O.pad iy (by omega))] at r
  have b := Z.leak (by omega : 1 ≤ N) iy hv
  rw [Nat.cast_one,one_mul] at b
  rw [← O.isometry y⁻¹ (O.U (y*x*y⁻¹) *ᵥ v - v),mulVec_sub,← r]
  apply (Z.off_sq (by omega) hx near cp (by rw [O.isometry]; exact b)).trans
  rw [O.isometry]

theorem squared_spin (s : Alphabet S) (sub : S ⊆ P.dom) (hn : 4 ≤ N)
    (inc : spin S T j ⊆ P.dom^2) (near : ∀ x ∈ T, Z.NearSq x c) (cp : 0 ≤ c)
    (hx : x ∈ spin S T j) : Z.NearSq x (c+j*(12*ε^2)) := by
  induction j generalizing x with
  | zero =>
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_spin.mp hx
    rw [pow_zero,mem_one] at hy
    simpa [hy] using near z hz
  | succ j ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_spin.mp hx
    rw [pow_succ'] at hy
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hy
    have mem : v*z*v⁻¹ ∈ spin S T j := mem_spin.mpr ⟨_,hv,_,hz,rfl⟩
    have p := (spin_mono s (Nat.le_succ j)).trans inc
    have a := Z.squared_step (by omega) (p mem) (sub hu) (ih p mem) (by positivity)
    rw [show u*v*z*(u*v)⁻¹ = u*(v*z*v⁻¹)*u⁻¹ by group,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact a

end BGT.Walks.Slice
