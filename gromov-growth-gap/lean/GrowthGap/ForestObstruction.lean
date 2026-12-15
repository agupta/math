module
public import GrowthGap.ForestScale
public import GrowthGap.ShortKernels

/-! A single short perfect normal subgroup invisible to all quotients
with short generators of the kernel. -/

@[expose] public noncomputable section
namespace BGT.Forest
open Finset Subgroup Gap
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {S : Finset G} {m D : ℕ}

structure Sparse (S : Finset G) (m D : ℕ) : Prop extends Budget m D where
  s : Alphabet S
  top : gen S = ⊤
  cap : (S^radius D).card < 2^m

namespace Sparse

variable (v : Sparse S m D)
include v

theorem smaller {n : ℕ} (le : n ≤ radius D) : (S^n).card < 2^m :=
  (card_le_card (pow_subset_pow_right v.s.unit le)).trans_lt v.cap

theorem room : Room S m (width D) :=
  ⟨v.s,v.top,v.pos,v.smaller v.toBudget.spin⟩

theorem finish (h : Built S (width D) (⊤ : Subgroup G)) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ Group.IsNilpotent N := by
  obtain ⟨k,s⟩ := h
  have cap := (v.smaller v.toBudget.series).trans_le
    (Nat.le_mul_of_pos_right (2^m) (Finset.card_pos.mpr
      (show (S^width D).Nonempty from ⟨1,one_mem_pow v.s.unit⟩)))
  have big : ShortSeries (S^(2*width D)) k (⊤ : Subgroup G) := by
    have le : S^width D ⊆ S^(2*width D) := pow_subset_pow_right v.s.unit (by omega)
    generalize eq : (⊤ : Subgroup G) = H at s ⊢
    clear eq
    induction s with
    | start xs d => exact .start (xs.trans le) d
    | extend _ a c ih => exact ih.extend a c
    | abelian _ xs ys a der ih => exact ih.abelian (xs.trans le) (ys.trans le) a der
  obtain ⟨_,N,_,c,n⟩ := series_bound v.s v.pos cap big
  exact ⟨N,c.finiteIndex,n⟩

theorem kernel_core_at {R : ℕ} (long : width D ≤ R) (bad : ¬ Built S R ⊤) :
    ∃ P : Subgroup G, Node S (width D) P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∀ K : Subgroup G, KernelAt S D K → P ≤ K) ∧ ¬ Built S R P := by
  have b := v.toBudget
  have size : m ≤ 2^height m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  have base : KernelAt S D ⊤ := v.room.kernel (top_admissible G D)
  obtain ⟨N,t,all⟩ := v.room.root_of (p := KernelAt S D) base (fun q => q.2.norm) size
  have leaf {K} (q : KernelAt S D K) := q.2.mono v.s b.lo
  have le : root m D ≤ width D := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans b.fit.room
  have small : Node S (root m D) N := t.short_of v.room b.min leaf le
  have d : Builder S (width D) (Built S R) :=
    ⟨fun a c l n => (a.mono v.s long).abelian (c.mono v.s long) l n,
      fun l _ e h => h.grow l ⟨_,e⟩⟩
  have no : ¬ Built S R N := by
    intro start
    apply bad
    apply t.complete v.room b.min leaf _ b.fit d start
    intro A P K a q large fit
    letI := q.1
    exact v.room.cross_short (q.2.mono v.s (b.lo.trans large)) inferInstance
      (b.min.trans large) fit.room long
  obtain ⟨P,u,sub,perfect,inf,fail⟩ :=
    small.core v.room (v.smaller b.intrinsic) b.bottom long no
  refine ⟨P,u,inf,perfect,?_,fail⟩
  intro K a
  obtain ⟨X,_,xs,e⟩ := u.words
  rw [← e]
  exact gen_le.mpr fun x hx => all x (xs hx) (sub (e ▸ letter hx)) K a

theorem core_at {R : ℕ} (long : width D ≤ R) (bad : ¬ Built S R ⊤) :
    ∃ P : Subgroup G, Node S (width D) P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∀ K : Subgroup G, Admissible K D → P ≤ K) ∧ ¬ Built S R P := by
  obtain ⟨P,u,inf,perf,k,no⟩ := v.kernel_core_at long bad
  exact ⟨P,u,inf,perf,fun K a => k K (v.room.kernel a),no⟩

theorem kernel_core (bad : ¬∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) :
    ∃ P : Subgroup G, Node S (width D) P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∀ K : Subgroup G, KernelAt S D K → P ≤ K) ∧ ¬ Built S (width D) P :=
  v.kernel_core_at le_rfl (fun b => bad (v.finish b))

theorem core (bad : ¬∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H) :
    ∃ P : Subgroup G, Node S (width D) P ∧ Infinite P ∧ ⁅P,P⁆ = P ∧
      (∀ K : Subgroup G, Admissible K D → P ≤ K) ∧ ¬ Built S (width D) P := by
  exact v.core_at le_rfl (fun b => bad (v.finish b))

end Sparse
end BGT.Forest
