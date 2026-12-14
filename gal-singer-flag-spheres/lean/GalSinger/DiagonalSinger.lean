import GalSinger.Interfaces

/-!
# §2.3: the role of stable flatness (Lemma 2.3, Proposition 2.4, Corollary 2.5)

* **Proposition 2.4** (paper ll. 291–304): if `Tor_i^{kG}(D, D) = 0` for all
  `i > 0`, then `H_p(P; D) = 0` for `2p ≠ r`.  The proof is assembled
  unconditionally from the degree bound (2.2) of Theorem 2.2
  (`DiagonalModel.degree_bound`, machine-checked in `TateSquare.lean`) and three
  classical interfaces: Steenrod's diagonal model, Lemma 2.3, and duality with
  local coefficients (see `GalSinger/Interfaces.lean`).
* **The Tate module (2.3)** (paper ll. 306–316): for a ring with involution `D`,
  `𝕋(D) = {a : a* = a} / {b + b*}` with `d · [a] = [d a d*]`.  We prove that
  this is well defined and is a left `D`-module.  The cross terms in the rule for
  a sum of scalars have the form `b + b*` (l. 315), and a ring map respecting
  the involutions induces a semilinear map (l. 316).  This holds in every
  characteristic and needs no hypothesis on `D`.
* **Corollary 2.5, last clause** (paper l. 325, cohomological part): for odd
  `r`, every `H_p(P; D)` vanishes.

**Not formalised:** the isomorphism `⊕_p H^p(P; 𝒟) ≅ 𝕋(D)` of Corollary 2.5.
It needs Lemma 2.1(4) surjectivity and the identification of the top cohomology
with `D` (ll. 328–336).  See `AUDIT.md` §5.
-/

namespace GalSinger

open GalSinger.Interfaces

section Prop24

variable {k : Type*} [Field k] [CharP k 2]
  {V : Type*} [AddCommGroup V] [Module k V] {VB : Type*} [AddCommGroup VB] [Module k VB]
  {A : GradedComplex k V} {B : TateComplex k VB} {r : ℤ} {HD TorV : ℤ → Prop}

/-- First step of Proposition 2.4 (ll. 296–297): `H^p(P; 𝒟) = 0` for `2p < r`. -/
theorem cohomVanishes_of_tor (S : SteenrodDiagonal A B) (L : TorIdentification r B TorV)
    (hTor : ∀ i > 0, TorV i) (p : ℤ) (hp : 2 * p < r) : A.CohomVanishes p :=
  S.degree_bound p fun q hq => L.vanish q (hTor _ (by omega))

/-- **Proposition 2.4** (paper ll. 291–304). -/
theorem prop_2_4 (S : SteenrodDiagonal A B) (L : TorIdentification r B TorV)
    (hTor : ∀ i > 0, TorV i) (PD : LocalCoefficientDuality r A HD)
    (CD : CochainChainDuality A HD) (p : ℤ) (hp : 2 * p ≠ r) : HD p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact CD.dual p (cohomVanishes_of_tor S L hTor p hlt)
  · have h := PD.pd (r - p) (cohomVanishes_of_tor S L hTor (r - p) (by omega))
    rwa [sub_sub_cancel] at h

/-- Corollary 2.5, cohomological content of "`𝕋(D) = 0` when `r` is odd":
for odd `r` all of `H_*(P; D)` vanishes. -/
theorem homology_vanishes_of_odd (S : SteenrodDiagonal A B) (L : TorIdentification r B TorV)
    (hTor : ∀ i > 0, TorV i) (PD : LocalCoefficientDuality r A HD)
    (CD : CochainChainDuality A HD) (hr : Odd r) (p : ℤ) : HD p :=
  prop_2_4 S L hTor PD CD p (by rintro rfl; exact (Int.not_odd_iff_even.mpr (even_two_mul p)) hr)

end Prop24

/-! ### The Tate module of a ring with involution -/

section TateModule

variable (D : Type*) [Ring D] [StarRing D]

/-- The traces `b + b*`, as an additive subgroup of the self-adjoint elements. -/
def traces : AddSubgroup (selfAdjoint D) where
  carrier := {a | ∃ b : D, (a : D) = b + star b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a c ⟨b, hb⟩ ⟨e, he⟩
    exact ⟨b + e, by simp only [AddSubgroup.coe_add, hb, he, star_add]; abel⟩
  neg_mem' := by
    rintro a ⟨b, hb⟩
    exact ⟨-b, by simp only [NegMemClass.coe_neg, hb, star_neg]; abel⟩

/-- **The Tate module (2.3)**: `𝕋(D) = {a : a* = a} / {b + b*}`. -/
def TateModule : Type _ := selfAdjoint D ⧸ traces D

instance : AddCommGroup (TateModule D) :=
  inferInstanceAs (AddCommGroup (selfAdjoint D ⧸ traces D))

variable {D}

/-- The class of a self-adjoint element in `𝕋(D)`. -/
def TateModule.mk (a : selfAdjoint D) : TateModule D := QuotientAddGroup.mk a

theorem TateModule.mk_add (a b : selfAdjoint D) :
    TateModule.mk (a + b) = TateModule.mk a + TateModule.mk b := rfl

theorem TateModule.mk_eq_mk {a b : selfAdjoint D} :
    TateModule.mk a = TateModule.mk b ↔ -a + b ∈ traces D := QuotientAddGroup.eq

theorem TateModule.induction_on {p : TateModule D → Prop} (x : TateModule D)
    (h : ∀ a, p (TateModule.mk a)) : p x :=
  QuotientAddGroup.induction_on x h

/-- `a ↦ d a d*` on self-adjoint elements. -/
def conj (d : D) : selfAdjoint D →+ selfAdjoint D where
  toFun a := ⟨d * a * star d, selfAdjoint.mem_iff.mpr
    (IsSelfAdjoint.conjugate (selfAdjoint.mem_iff.mp a.2) d)⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add, add_mul]

@[simp] theorem coe_conj (d : D) (a : selfAdjoint D) : (conj d a : D) = d * a * star d := rfl

theorem conj_traces (d : D) : traces D ≤ (traces D).comap (conj d) := by
  rintro a ⟨b, hb⟩
  refine ⟨d * b * star d, ?_⟩
  simp only [coe_conj, hb, star_mul, star_star, mul_add, add_mul, mul_assoc]

/-- The cross terms of `(d + e) a (d + e)*` form a trace (l. 315). -/
theorem conj_add_sub_mem (d e : D) (a : selfAdjoint D) :
    conj (d + e) a - conj d a - conj e a ∈ traces D := by
  refine ⟨d * a * star e, ?_⟩
  have ha : star (a : D) = a := selfAdjoint.mem_iff.mp a.2
  simp only [AddSubgroupClass.coe_sub, coe_conj, star_add, star_mul, star_star, ha, mul_add,
    add_mul, mul_assoc]
  abel

/-- The action `d · [a] = [d a d*]`. -/
def tateSmul (d : D) : TateModule D →+ TateModule D :=
  QuotientAddGroup.map _ _ (conj d) (conj_traces d)

theorem tateSmul_mk (d : D) (a : selfAdjoint D) :
    tateSmul d (TateModule.mk a) = TateModule.mk (conj d a) := rfl

/-- **`𝕋(D)` is a left `D`-module** (paper ll. 314–315). -/
instance : Module D (TateModule D) where
  smul d x := tateSmul d x
  one_smul x := by
    induction x using TateModule.induction_on with
    | h a =>
      change tateSmul 1 _ = _
      rw [tateSmul_mk]; congr 1; ext; simp
  mul_smul d e x := by
    induction x using TateModule.induction_on with
    | h a =>
      change tateSmul (d * e) _ = tateSmul d (tateSmul e _)
      rw [tateSmul_mk, tateSmul_mk, tateSmul_mk]; congr 1; ext
      simp only [coe_conj, star_mul, mul_assoc]
  smul_zero d := map_zero (tateSmul d)
  smul_add d x y := map_add (tateSmul d) x y
  add_smul d e x := by
    induction x using TateModule.induction_on with
    | h a =>
      change tateSmul (d + e) _ = tateSmul d _ + tateSmul e _
      rw [tateSmul_mk, tateSmul_mk, tateSmul_mk, ← TateModule.mk_add, TateModule.mk_eq_mk]
      have : -conj (d + e) a + (conj d a + conj e a) =
          -(conj (d + e) a - conj d a - conj e a) := by abel
      rw [this]; exact neg_mem (conj_add_sub_mem d e a)
  zero_smul x := by
    induction x using TateModule.induction_on with
    | h a =>
      change tateSmul 0 _ = _
      rw [tateSmul_mk]
      have : conj (0 : D) a = 0 := by ext; simp
      rw [this]; rfl

theorem smul_mk (d : D) (a : selfAdjoint D) :
    d • TateModule.mk a = TateModule.mk (conj d a) := rfl

variable {E : Type*} [Ring E] [StarRing E]

/-- A ring map respecting the involutions maps self-adjoint elements to
self-adjoint elements. -/
def selfAdjointMap (f : D →+* E) (hf : ∀ a, f (star a) = star (f a)) :
    selfAdjoint D →+ selfAdjoint E where
  toFun a := ⟨f a, selfAdjoint.mem_iff.mpr (by rw [← hf, selfAdjoint.mem_iff.mp a.2])⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- **Functoriality** (paper l. 316): a ring map respecting the involutions
induces a map of Tate modules. -/
def tateMap (f : D →+* E) (hf : ∀ a, f (star a) = star (f a)) :
    TateModule D →+ TateModule E :=
  QuotientAddGroup.map _ _ (selfAdjointMap f hf) (by
    rintro a ⟨b, hb⟩
    exact ⟨f b, by simp [selfAdjointMap, hb, hf]⟩)

/-- The induced map is semilinear along `f`. -/
theorem tateMap_smul (f : D →+* E) (hf : ∀ a, f (star a) = star (f a)) (d : D)
    (x : TateModule D) : tateMap f hf (d • x) = f d • tateMap f hf x := by
  induction x using TateModule.induction_on with
  | h a =>
    rw [smul_mk]
    change TateModule.mk (selfAdjointMap f hf (conj d a)) =
      f d • TateModule.mk (selfAdjointMap f hf a)
    rw [smul_mk]; congr 1; ext
    simp [selfAdjointMap, hf]

end TateModule

end GalSinger
