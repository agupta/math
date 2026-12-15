module
public import GrowthGap.FiniteSeries

/-! A group separated by bounded quotients has a short chain giving
a diameter bound. The intersection of the kernels is handled at once. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Forest Gap Classical
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {m D E B : ℕ}

omit [Finite G] in
theorem Separated.chain (h : Separated G B) (budget : Forest.Budget m D) (le : B ≤ D)
    [DecidableEq G] {S : Finset G} (v : Room S m (width D)) :
    ShortChain (S^width D) (⊤ : Subgroup G) := by
  have size : m ≤ 2^Forest.height m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  obtain ⟨N,t,all⟩ := v.root D size
  have w : root m D ≤ width D := (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans
    budget.fit.room
  have small := (t.short v budget.min budget.lo w).mono v.s w
  have zero : N = ⊥ := by
    obtain ⟨X,_,sub,e⟩ := small.words
    rw [← e]
    apply eq_bot_iff.mpr
    apply gen_le.mpr
    intro x hx
    apply mem_bot.mpr
    by_contra ne
    obtain ⟨F,_,_,q,sur,sz,n⟩ := h x ne
    exact n (MonoidHom.mem_ker.mp (all _ (sub hx) (e ▸ letter hx) _
      (NormalDiameter.admissible (normalDiameter_of_card (sz.trans le)) sur)))
  apply t.finish v budget.min budget.lo budget.fit (chain_builder _ _)
  rw [zero]
  exact .start (fun _ hx => (mem_bot.mp hx).symm ▸ one_mem_pow v.s.unit)

theorem Separated.diameter (h : Separated G B) (pos : 1 ≤ B)
    (cap : Nat.card G < 2^m) (o : Orders G E) : Cayley G (width (m*B)*E*(m+1)) := by
  intro _ S s top
  have p := pos_of_cap cap
  have b : Forest.Budget m (m*B) := ⟨p,Nat.le_mul_of_pos_right _ pos⟩
  have v : Room S m (width (m*B)) := ⟨s,top,p,(count _).trans_lt cap⟩
  exact chain_diameter s cap o (h.chain b (Nat.le_mul_of_pos_left _ p) v)

end BGT.Diameter
