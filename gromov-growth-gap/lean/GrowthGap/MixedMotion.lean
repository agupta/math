module
public import GrowthGap.MixedShare

/-! Local isometric cocycles. We will apply the same walk estimates to
a translation, to the action on the columns of a projection and to the
conjugation action on a covariance. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral Gap
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {P : Law G} {N : ℕ} {S : Finset G} {A δ : ℝ}

/-- The algebraic part of an orbit, without a chosen walk or normalization. -/
structure Motion (S : Finset G) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) where
  act : G → Equiv.Perm ι
  b : G → ι → ℝ
  pos : 0 < N
  unit : 1 ∈ S
  inv : ∀ s ∈ S, s⁻¹ ∈ S
  zero : b 1 = 0
  join : ∀ x ∈ S^N, ∀ y ∈ S^N, b (x*y) = b x + shift (act x) *ᵥ b y

namespace Motion
variable (F : Motion S ι N)

def q (x : G) := len (F.b x)
def U (x : G) := shift (F.act x)

theorem isometry (x : G) (v : ι → ℝ) : len (F.U x *ᵥ v) = len v := moved_len _ _

theorem add {x y : G} (hx : x ∈ S^N) (hy : y ∈ S^N) :
    F.b (x*y) = F.b x + F.U x *ᵥ F.b y := F.join _ hx _ hy

theorem change {x y : G} (hx : x ∈ S^N) (hy : y ∈ S^N) :
    F.b (x*y) - F.b x = F.U x *ᵥ F.b y := by rw [F.add hx hy,add_sub_cancel_left]

theorem subadd {x y : G} (hx : x ∈ S^N) (hy : y ∈ S^N) :
    F.q (x*y) ≤ F.q x + F.q y := by
  unfold q
  rw [F.add hx hy]
  exact (len_add _ _).trans_eq (by rw [F.isometry])

theorem diff {x y : G} (hx : x ∈ S^N) (hy : y ∈ S^N) :
    F.q x ≤ F.q (x*y) + F.q y := by
  have t := len_diff (F.b x) (F.b (x*y))
  rw [len_comm,F.change hx hy,F.isometry] at t
  unfold q
  linarith

theorem diff_sq {x y : G} (hx : x ∈ S^N) (hy : y ∈ S^N) :
    F.q x^2 ≤ 2*(F.q (x*y)^2+F.q y^2) := by
  apply (pow_le_pow_left₀ (len_nn _) (F.diff hx hy) 2).trans
  linarith only [sq_nonneg (F.q (x*y)-F.q y)]

def fromVector (S : Finset G) (act : G → Equiv.Perm ι) (v : ι → ℝ)
    (pos : 0 < N) (unit : 1 ∈ S) (inv : ∀ s ∈ S, s⁻¹ ∈ S)
    (id : shift (act 1) *ᵥ v = v)
    (comp : ∀ x ∈ S^N, ∀ y ∈ S^N, shift (act (x*y)) *ᵥ v =
      shift (act x) *ᵥ shift (act y) *ᵥ v) : Motion S ι N where
  act := act
  b x := shift (act x) *ᵥ v - v
  pos := pos
  unit := unit
  inv := inv
  zero := sub_eq_zero.mpr id
  join x hx y hy := by rw [comp x hx y hy,mulVec_sub]; abel

end Motion

namespace Orbit
variable (O : Orbit P ι N A δ)

def motion : Motion P.dom ι N where
  act := O.act
  b := O.b
  pos := O.pos
  unit := O.unit
  inv := O.inv
  zero := O.zero
  join _ hx _ hy := O.add (O.pad hx (by omega)) (O.pad hy (by omega))

def table (M : Matrix ι ι ℝ) : ι × ι → ℝ := fun i => M i.1 i.2

omit [DecidableEq ι] in
theorem table_len (M : Matrix ι ι ℝ) : len (table M)^2 = mass M := by
  rw [len_sq,normSq,Fintype.sum_prod_type]
  rfl

theorem valid_entry {M : Matrix ι ι ℝ} (val : ∀ v, O.Valid (M *ᵥ v)) (j : ι) :
    O.Valid (fun i => M i j) := by
  have e := val (Pi.single j 1)
  rw [mulVec_single_one] at e
  exact e

def rows (M : Matrix ι ι ℝ) (val : ∀ v, O.Valid (M *ᵥ v)) : Motion P.dom (ι × ι) N :=
  Motion.fromVector P.dom (fun x => (O.act x).prodCongr (Equiv.refl _)) (table M)
    O.pos O.unit O.inv (by
      funext i
      simpa only [table,Local.Paths.shift_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
        Equiv.refl_symm,Equiv.refl_apply,U] using congrFun (O.valid_entry val i.2).1 i.1)
    (by
      intro x hx y hy
      funext i
      simpa only [table,Local.Paths.shift_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
        Equiv.refl_symm,Equiv.refl_apply,U] using
          congrFun ((O.valid_entry val i.2).2 x hx y hy) i.1)

def both (M : Matrix ι ι ℝ) (sym : M.IsHermitian) (val : ∀ v, O.Valid (M *ᵥ v)) :
    Motion P.dom (ι × ι) N := by
  have e (i j) : M i j = M j i := by
    simpa using (congrFun (congrFun sym j) i)
  apply Motion.fromVector P.dom (fun x => (O.act x).prodCongr (O.act x)) (table M)
    O.pos O.unit O.inv
  · have one (i j) : M ((O.act 1).symm i) j = M i j := by
      simpa only [U,Local.Paths.shift_apply] using congrFun (O.valid_entry val j).1 i
    funext i
    simp only [table,Local.Paths.shift_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map]
    rw [one,e,one,e]
  · intro x hx y hy
    have comp (i j) : M ((O.act (x*y)).symm i) j =
        M ((O.act y).symm ((O.act x).symm i)) j := by
      simpa only [U,Local.Paths.shift_apply] using congrFun ((O.valid_entry val j).2 x hx y hy) i
    funext i
    simp only [table,Local.Paths.shift_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map]
    rw [comp,e,comp,e]

theorem both_sq {M : Matrix ι ι ℝ} (sym : M.IsHermitian) (val : ∀ v, O.Valid (M *ᵥ v))
    (s : G) : (O.both M sym val).q s ^ 2 = mass (O.U s*M-M*O.U s) := by
  rw [Motion.q,len_sq,normSq,Fintype.sum_prod_type,U,shift_diff]
  simp only [both,Motion.fromVector,table,Pi.sub_apply,Local.Paths.shift_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map]
  rw [← Equiv.sum_comp (O.act s) (fun i =>
    ∑ j, (M ((O.act s).symm i) ((O.act s).symm j) - M i j)^2)]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (O.act s) (fun j =>
    (M ((O.act s).symm (O.act s i)) ((O.act s).symm j) - M (O.act s i) j)^2)]
  simp

end Orbit
end BGT.Walks
