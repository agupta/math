module
public import GrowthGap.WideTrap

/-! A short series in the quotient. Finite bottoms and finite
extensions use no diameter estimates in the relative problem. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks Subgroup
open scoped Pointwise commutatorElement

variable {G F : Type} [Group G] [DecidableEq G] [Group F] [DecidableEq F]
  {H K : Subgroup G} {S T X Y B : Finset G} {k i n D : ℕ}

inductive Built (B : Finset G) : Subgroup G → Prop
  | start {H : Subgroup G} (fin : Finite H) : Built B H
  | cover {H K : Subgroup G} (prev : Built B H) (le : H ≤ K) (fi : Covers H K) : Built B K
  | abelian {X Y : Finset G} (prev : Built B (gen Y))
      (xs : X ⊆ B) (ys : Y ⊆ B) (le : gen Y ≤ gen X) (der : ⁅gen X,gen X⁆ ≤ gen Y) :
      Built B (gen X)

omit [DecidableEq G] in
theorem Built.of_series (a : Series B i H) : Built B H := by
  induction a with
  | start fin => exact .start fin
  | extend _ sub fi ih => exact ih.cover sub fi
  | abelian _ x y eq ih =>
    exact ih.abelian x y (eq.le.trans (commutator_le_self _)) eq.ge

theorem Built.pullback {U L : Finset F} (a : Built B H) (q : F →* G)
    (sur : Function.Surjective q) (ker : gen U = q.ker) (sub : U ⊆ L)
    (d : FiniteDown (gen U)) (room : B ⊆ L.image q) :
    ∃ r, ShortSeries L r (H.comap q) := by
  induction a with
  | start fin =>
    exact ⟨0,(Series.start (B := B) fin).preimage q sur ker sub d room⟩
  | cover _ le fi ih =>
    obtain ⟨r,old⟩ := ih
    exact ⟨r,old.extend (Subgroup.comap_mono le) (fi.preimage q sur)⟩
  | @abelian X Y _ x y le der ih =>
    obtain ⟨r,old⟩ := ih
    obtain ⟨V,v,ev⟩ := preimage_gen q ker sub (y.trans room)
    obtain ⟨W,w,ew⟩ := preimage_gen q ker sub (x.trans room)
    rw [← ev] at old
    rw [← ew]
    refine ⟨r+1,old.abelian w v ?_ ?_⟩
    · rw [ev,ew]; exact Subgroup.comap_mono le
    rw [ev,ew]
    apply Subgroup.map_le_iff_le_comap.mp
    rw [Subgroup.map_commutator]
    exact (Subgroup.commutator_mono (Subgroup.map_le_iff_le_comap.mpr le_rfl)
      (Subgroup.map_le_iff_le_comap.mpr le_rfl)).trans der

theorem Built.tower (v : ShortTower S X B k i) (chain : Built B (gen (tier S X k i))) :
    Built B (gen X) := by
  suffices ∀ j ≤ i, Built B (gen (tier S X k j)) → Built B (gen X) from this i le_rfl chain
  intro j hj
  induction j with
  | zero => exact id
  | succ j ih =>
    intro h
    apply ih (by omega)
    refine h.abelian (v.sub j (by omega)) (v.sub _ hj) ?_ ?_ <;>
      rw [v.eq _ hj,v.eq j (by omega),derivedAt]
    exact commutator_le_self _

theorem Built.over (v : ShortTower S X B k i) (ys : Y ⊆ B) (le : gen Y ≤ gen X)
    (norm : gen X ≤ (Subgroup.normalizer (gen Y))) (last : derivedAt (gen X) i ≤ gen Y)
    (chain : Built B (gen Y)) : Built B (gen X) := by
  have step (j) (hj : j ≤ i) :
      Built B (gen (tier S X k j) ⊔ gen Y) → Built B (gen X) := by
    induction j with
    | zero => rw [tier,sup_eq_left.mpr le]; exact id
    | succ j ih =>
      intro h
      apply ih (by omega)
      rw [← gen_union] at h ⊢
      refine h.abelian (union_subset (v.sub j (by omega)) ys)
        (union_subset (v.sub _ hj) ys) ?_ ?_ <;>
        rw [gen_union,gen_union,v.eq _ hj,v.eq j (by omega),derivedAt]
      · exact sup_le_sup (commutator_le_self _) le_rfl
      exact derived_sup_le ((derivedAt_le _ _).trans norm)
  apply step i le_rfl
  rwa [v.eq i le_rfl,sup_eq_right.mpr last]

end BGT.Gap.Squared
