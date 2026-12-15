module
public import GrowthGap.FactorBound
public import GrowthGap.SectionGapStatement

/-! Any simple quotient of a detected image would contradict the
large diameter of the induced action. -/

@[expose] public noncomputable section
namespace BGT.Factors
open Finset Subgroup Gap Classical
open scoped Pointwise commutatorElement

variable {G F M : Type} [Group G] [Group F] [Group M] {m b : ℕ}

theorem factor_sections {q : G →* F} (sur : Function.Surjective q)
    {f : G →* M} (onto : Function.Surjective f) (le : q.ker ≤ f.ker)
    (small : SmallSections F b) : SmallSections M b := by
  let t := q.liftOfSurjective sur ⟨f,le⟩
  apply small.image (q := t)
  intro x
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨q y,q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sur) ⟨f,le⟩ y⟩

theorem invisible [DecidableEq G] {S : Finset G} (s : Alphabet S) (top : gen S = ⊤)
    (big : 2 ≤ b) (p : 1 ≤ m) (cap : (S^Forest.radius (barrier m b)).card < 2^m)
    (bad : ¬∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N) :
    ∃ P : Subgroup G, P.Normal ∧ Group.FG P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧ ¬SectionVisible P b := by
  obtain ⟨md,bd⟩ := barrier_high p b
  obtain ⟨P,n,fg,inf,perf,_,all⟩ :=
    simpleFactorGap G S s.unit s.inv top m (barrier m b) p md cap bad
  refine ⟨P,n,fg,inf,perf,?_⟩
  rintro ⟨F,_,_,q,mem,small⟩
  let f := q.rangeRestrict
  have sm : SmallSections q.range b := SmallSections.sub small _
  have sub : ¬P ≤ f.ker := by unfold f; rwa [MonoidHom.ker_rangeRestrict]
  letI : Nontrivial (P.map f) := (P.map f).nontrivial_iff_ne_bot.mpr
    (fun e => sub ((Subgroup.map_eq_bot_iff _).mp e))
  obtain ⟨T,_,_,t,onto⟩ := simple_quotient (P.map f)
  letI : Finite T := Finite.of_surjective t onto
  have size := sm _ T t onto
  let h := t.comp (f.subgroupMap P)
  obtain ⟨full,cases⟩ := all T h (onto.comp (f.subgroupMap_surjective P))
  obtain ⟨_,lt,ι,_,_,few,M,u,sur,_,_,outside,_,kill⟩ :=
    cases.resolve_left (no_slow (size.trans bd))
  have le : f.ker ≤ u.ker := by
    apply kill f.ker inferInstance
    intro x hx
    have e : f.subgroupMap P x = 1 := Subtype.ext (MonoidHom.mem_ker.mp hx)
    exact (congrArg t e).trans t.map_one
  apply no_long big full size lt few (factor_sections q.rangeRestrict_surjective sur le sm)
  obtain ⟨x,out⟩ := outside
  have y := alpha_image u s
  have eq : gen (S.image u) = ⊤ := by rw [gen_image,top,image_top sur]
  refine ⟨_,_,y.unit,y.inv,?_,x,?_,out⟩
  · rw [show Subgroup.closure _ = ⊤ from eq]; infer_instance
  exact eq.ge (mem_top _)

end BGT.Factors
