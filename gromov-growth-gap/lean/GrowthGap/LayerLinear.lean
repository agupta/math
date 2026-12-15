module
public import GrowthGap.SolvableLinear
public import GrowthGap.DigitBasis

/-! A soluble action on a finitely generated abelian group is trivial
modulo every prime after logarithmically many derived steps. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Submodule Module LinearLength
open scoped Pointwise

variable {G A : Type} [Group G] [AddCommGroup A] {m n i p : ℕ}

theorem finite_field {K V : Type} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (sol : Subgroup.derivedSeries G i ≤ ρ.ker)
    {F : Fin n → V} (full : span K (Set.range F) = ⊤) (le : n ≤ m) :
    Subgroup.derivedSeries G (cost m) ≤ ρ.ker := by
  let : Module.Finite K V := ⟨full ▸ fg_span (Set.finite_range F)⟩
  let : Finite V := Module.finite_of_finite K
  let : Finite (End K V) := Finite.of_injective _ LinearMap.coe_injective
  let : Finite (End K V)ˣ := Finite.of_injective _ Units.val_injective
  let : Group.IsSolvable ρ.asGroupHom.range := by
    refine ⟨i,?_⟩
    rw [← Subgroup.map_derivedSeries_eq ρ.asGroupHom.rangeRestrict_surjective]
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Subtype.ext (Units.ext (MonoidHom.mem_ker.mp (sol hx)))
  have size := finrank_le_of_span_eq_top full
  rw [Fintype.card_fin] at size
  exact (Subgroup.derivedSeries_antitone G (cost_mono (size.trans le))).trans
    (pull_image ρ (solvableLinearLength _ _ _ (imageRep ρ)))

def toPrime (p : ℕ) [Module (ZMod p) A] (ρ : Representation ℤ G A) :
    Representation (ZMod p) G A where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl

theorem prime_full [Fact p.Prime] [Module (ZMod p) A] {F : Fin n → A}
    (sp : span ℤ (Set.range F) = ⊤) : span (ZMod p) (Set.range F) = ⊤ := by
  apply (restrictScalars_eq_top_iff ℤ (ZMod p) A).mp
  exact top_unique (sp ▸ span_le_restrictScalars ℤ (ZMod p) (Set.range F))

theorem killed_prime [Fact p.Prime] [Module (ZMod p) A] (ρ : Representation ℤ G A)
    (act : ∀ a ∈ Subgroup.derivedSeries G i, ∀ x : A, ρ a x = x) {F : Fin n → A}
    (sp : span ℤ (Set.range F) = ⊤) (le : n ≤ m)
    {g : G} (hg : g ∈ Subgroup.derivedSeries G (cost m)) (x : A) : ρ g x = x := by
  have t : Subgroup.derivedSeries G i ≤ (toPrime p ρ).ker := fun a ha => ker_iff.mpr (act a ha)
  exact ker_iff.mp (finite_field _ t (prime_full (p := p) sp) le hg) x

theorem mod_prime [Fact p.Prime] (ρ : Representation ℤ G A) (sol : Subgroup.derivedSeries G i ≤ ρ.ker)
    {F : Fin n → A} (full : span ℤ (Set.range F) = ⊤) (le : n ≤ m)
    {g : G} (hg : g ∈ Subgroup.derivedSeries G (cost m)) (x : A) :
    ρ g x - x ∈ (p : ℤ) • (⊤ : Submodule ℤ A) := by
  let P := (p : ℤ) • (⊤ : Submodule ℤ A)
  have st : ∀ a : G, P ≤ P.comap (ρ a) := by
    intro a y hy
    obtain ⟨z,_,rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hy
    change ρ a _ ∈ P
    rw [map_smul]
    exact smul_mem_pointwise_smul _ _ _ trivial
  let : Module (ZMod p) (A ⧸ P) := AddCommGroup.zmodModule (n := p) (by
    intro y
    obtain ⟨z,rfl⟩ := P.mkQ_surjective y
    rw [← Nat.cast_smul_eq_nsmul ℤ,← map_smul,mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero P).mpr (smul_mem_pointwise_smul _ _ _ trivial))
  have sp : span ℤ (Set.range (P.mkQ ∘ F)) = ⊤ := by
    rw [Set.range_comp,← map_span,full,Submodule.map_top,LinearMap.range_eq_top_of_surjective _
      P.mkQ_surjective]
  have act : ∀ a ∈ Subgroup.derivedSeries G i, ∀ y, ρ.quotient P st a y = y := by
    intro a ha y
    obtain ⟨z,rfl⟩ := P.mkQ_surjective y
    change P.mkQ (ρ a z) = P.mkQ z
    rw [MonoidHom.mem_ker.mp (sol ha),one_apply_eq_self]
  exact (Submodule.Quotient.eq P).mp
    (killed_prime (p := p) (ρ.quotient P st) act sp le hg (P.mkQ x))

end BGT.Layers
