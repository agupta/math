module
public import GrowthGap.LayerSteps
public import Mathlib.Tactic.Ring

/-! The depth of the derived group acting trivially on an abelian layer. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Submodule Module LinearLength Digits
open scoped Pointwise

variable {G A : Type} [Group G] [AddCommGroup A] {m i : ℕ}
  {ρ : Representation ℤ G A} {E : Set A} {T : Set G}

def extra (m : ℕ) := 2*Nat.log 2 m + 5
def stage (m : ℕ) := cost m + extra m
def depth (m : ℕ) := stage m + (Nat.log 2 m + 1)
def limit (m : ℕ) := 80*(Nat.log 2 m + 1)

theorem enough (m : ℕ) : m*(m+3) < 2^extra m := by
  have sm := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  rw [pow_succ] at sm
  have pos : 0 < (2:ℕ)^(Nat.log 2 m) := Nat.pow_pos (by decide)
  rw [extra,pow_add,mul_comm 2 (Nat.log 2 m),pow_mul]
  nlinarith [Nat.mul_le_mul sm.le sm.le]

theorem limit_le (m : ℕ) : depth m + 1 ≤ limit m := by
  unfold limit depth stage extra cost
  omega

theorem limit_pow (m : ℕ) : limit m < 2^(limit m - 1 - depth m) := by
  have le : 7 + Nat.log 2 m ≤ limit m - 1 - depth m := by
    unfold limit depth stage extra cost
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [pow_add,limit]
  have low := Nat.lt_two_pow_self (n := Nat.log 2 m)
  omega

theorem central_action (ft : T.Finite) (fe : E.Finite) (full : span ℤ E = ⊤)
    (sol : Subgroup.derivedSeries G i ≤ ρ.ker) (gen : Subgroup.closure T = Subgroup.derivedSeries G (stage m))
    (sym : ∀ t ∈ T, t⁻¹ ∈ T) (small : Blocked (pool ρ T E m) m) :
    Subgroup.derivedSeries G (depth m) ≤ ρ.ker := by
  have sp : span ℤ (pool ρ T E m) = ⊤ :=
    top_unique (full ▸ span_mono (pool_contains ρ T E m))
  obtain ⟨k,lt,F,h⟩ := small.spanning sp
  have endpt : chain ρ T E (m+1) = ⊥ := by
    have big := enough m
    generalize hb : 2^extra m = b at big
    cases b with
    | zero => omega
    | succ b =>
      apply chain_trivial ft fe full small _ big
      intro p hp t ht x
      let : Fact p.Prime := ⟨hp⟩
      have mem : t ∈ Subgroup.derivedSeries G (stage m) := gen ▸ Subgroup.subset_closure ht
      rw [← hb]
      exact congruence ρ sol h lt.le (extra m) mem x
  have down := chain_down ρ T full
  have one : Subgroup.derivedSeries G (stage m) ≤ shifts ρ down 1 := by
    rw [← gen,Subgroup.closure_le]
    exact fun t ht => ⟨on_chain ρ E ht,on_chain ρ E (sym t ht)⟩
  have zero : chain ρ T E 0 = ⊤ := full
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearMap.ext
  intro x
  have sh := shift_derived down (fun _ hx => (one hx).1) (Nat.log 2 m+1) hg
  have hx : x ∈ chain ρ T E 0 := by rw [zero]; trivial
  have mem := sh.1 _ _ hx
  rw [zero_add] at mem
  have low := down (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m) mem
  rw [endpt,Submodule.mem_bot] at low
  exact sub_eq_zero.mp low

end BGT.Layers
