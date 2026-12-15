module
public import GrowthGap.SimpleSmall
public import GrowthGap.SimpleAction

/-! Any counterexample gives either a small proper ball in a nonabelian
simple group or a large diameter in a finite action on simple factors. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Forest Factors Gap Classical
open scoped Pointwise commutatorElement

variable {G V : Type} [Group G] [Group V] {P : Subgroup G} {m D : ℕ}

theorem Factors.visible [P.Normal] [Nontrivial V] {a : G →* MulAut V} {t : P →* V}
    (perf : ⁅P,P⁆ = P) (sur : Function.Surjective t)
    (lift : ∀ (g : G) (x : P), a g (t x) = t (LinearLength.conjugation P g x)) :
    ¬ P ≤ a.ker := by
  intro le
  have trivial_action (x : V) : MulAut.conj x = 1 := by
    obtain ⟨p,rfl⟩ := sur x
    exact (Factors.inner sur lift p).symm.trans (MonoidHom.mem_ker.mp (le p.property))
  apply (bot_ne_top : (⊥ : Subgroup V) ≠ ⊤)
  rw [← perfect_image sur (perfect_subgroup perf)]
  symm
  apply commutator_eq_bot_iff_le_centralizer.mpr
  intro x _
  refine mem_centralizer_iff.mpr fun y _ => ?_
  have h := DFunLike.congr_fun (trivial_action y) x
  exact mul_inv_eq_iff_eq_mul.mp (show y*x*y⁻¹ = x from h)

variable [DecidableEq G] {S : Finset G}

set_option exponentiation.threshold 400 in
theorem Factors.context (v : Sparse S m D) (u : Node S (width D) P) :
    ∃ Y : Finset P, Room Y m (window D) := by
  have budget := Nat.mul_le_mul_left (width D) (window_size v.toBudget)
  unfold width at budget
  rw [← pow_add] at budget
  obtain ⟨Y,y,top,cap,_⟩ := u.inside (v.smaller budget)
  exact ⟨Y,y,top,v.pos,cap⟩

theorem simpleFactorGap : SimpleFactorGap := by
  intro G _ _ S one inv top m D pos le cap bad
  have v : Sparse S m D := ⟨⟨pos,le⟩,⟨one,inv⟩,top,cap⟩
  obtain ⟨P,u,inf,perf,k,_⟩ := v.kernel_core bad
  letI := u.norm
  letI := u.fg
  obtain ⟨Y,c⟩ := Factors.context v u
  refine ⟨P,u.norm,u.fg,inf,perf,simple_quotient P,?_⟩
  intro T _ _ f sur
  have full := perfect_image sur (perfect_subgroup perf)
  refine ⟨full,?_⟩
  by_cases slow : SlowSimpleBall T m D
  · exact Or.inl slow
  have lo : D ≤ window D := (show D ≤ 2*D by omega).trans (v.toBudget.two (by decide))
  obtain ⟨fin,lt,d⟩ := short_simple slow c lo sur
  obtain ⟨ι,ne,few,small,t,a,onto,lift,trans,kill⟩ :=
    Factors.action sur full c v.toBudget v.toBudget.root_le d
  have miss : ¬ KernelAt S D a.rangeRestrict.ker := by
    intro short
    have sub := k _ short
    rw [MonoidHom.ker_rangeRestrict] at sub
    exact visible perf onto lift sub
  refine Or.inr ⟨fin,lt,ι,ne,few,small,a.range,a.rangeRestrict,a.rangeRestrict_surjective,
    inner_mem onto lift,trans,?_,?_,?_⟩
  · intro _
    by_contra! h
    exact miss (.of_image v.s v.top (fun g => h _))
  · intro X xs e
    exact miss (.of_generators v.s inferInstance (finiteIndex_ker _) xs e)
  rw [MonoidHom.ker_rangeRestrict]
  exact kill

end BGT
