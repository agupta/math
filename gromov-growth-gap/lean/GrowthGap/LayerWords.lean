module
public import GrowthGap.LayerConjugation
public import GrowthGap.GapAlphabet

/-! Binary codes on short lifts of a full pool of conjugates. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset Gap Walks Digits
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [DecidableEq G] {H : Subgroup G}
  {S X T : Finset G} {n m L i : ℕ}

theorem lift_sum (a : Alphabet S) (F : Fin n → Layer H)
    (short : ∀ i, ∃ y : H, y.val ∈ S^L ∧ symbol y = F i) (u : Fin n → Fin 2) :
    ∃ y : H, y.val ∈ S^(n*L) ∧ symbol y = encode F 2 u := by
  induction n with
  | zero => exact ⟨1,one_mem_pow a.unit,by simp [symbol_one,encode,combo]⟩
  | succ n ih =>
    obtain ⟨y,hy,eq⟩ := ih (fun i => F i.succ) (fun i => short i.succ) (fun i => u i.succ)
    have e : encode F 2 u = ((u 0).val : ℤ) • F 0 + symbol y := by
      rw [eq]
      simp only [encode,combo,Fin.sum_univ_succ]
    rw [e,Nat.succ_mul,add_comm]
    obtain ⟨z,hz,h⟩ := short 0
    by_cases b : (u 0).val = 0
    · exact ⟨y,a.pad hy (by omega),by rw [b,Nat.cast_zero,zero_smul,zero_add]⟩
    exact ⟨z*y,mem_power hz hy,by
      rw [symbol_mul,h,show (u 0).val = 1 by omega,Nat.cast_one,one_smul]⟩

theorem words_blocked (a : Alphabet S) {E : Set (Layer H)}
    (short : ∀ x ∈ E, ∃ y : H, y.val ∈ S^L ∧ symbol y = x)
    (cap : (S^(m*L)).card < 2^m) : Blocked E m := by
  intro F mem inj
  choose y hy eq using lift_sum a F (fun i => short _ (mem i))
  let f : (Fin m → Fin 2) → ↥(S^(m*L)) := fun u => ⟨(y u).val,hy u⟩
  have good : Function.Injective f := by
    intro u v e
    apply inj
    rw [← eq,← eq v]
    exact congrArg symbol (Subtype.ext (congrArg (fun w : ↥(S^(m*L)) => w.val) e))
  have b := Nat.card_le_card_of_injective f good
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe] at b
  exact cap.not_ge b

variable [H.Normal]

theorem pool_short (a : Alphabet S) (t : T ⊆ S^L) (s : X ⊆ S^L)
    (x : Layer H) (hx : x ∈ pool (action H) (T : Set G)
      (symbol '' {x : H | x.val ∈ X}) m) :
    ∃ y : H, y.val ∈ S^((2*m+1)*L) ∧ symbol y = x := by
  obtain ⟨j,le,g,hg,_,⟨z,hz,rfl⟩,rfl⟩ := hx
  have gw : g ∈ S^(m*L) := by
    rw [mul_comm,pow_mul]
    rw [← coe_pow] at hg
    exact (a.power L).pad (pow_subset_pow_left t hg) le
  refine ⟨LinearLength.conjugation H g z,?_,(action_symbol g z).symm⟩
  rw [LinearLength.conjugation_apply,show (2*m+1)*L = m*L+L+m*L by ring]
  exact mem_power (mem_power gw (s hz)) (inv_power a.inv gw)

theorem short_central (a : Alphabet S) (t : T ⊆ S^L) (s : X ⊆ S^L)
    (gens : gen X = H) (ts : Alphabet T) (tg : gen T = Subgroup.derivedSeries G (stage m))
    (sol : Subgroup.derivedSeries G i ≤ H) (cap : (S^(m*((2*m+1)*L))).card < 2^m) :
    ⁅Subgroup.derivedSeries G (depth m), H⁆ ≤ ⁅H,H⁆ := by
  have fin : {x : H | x.val ∈ X}.Finite :=
    X.finite_toSet.preimage Subtype.val_injective.injOn
  exact action_central (central_action T.finite_toSet (fin.image symbol) (symbol_span gens)
    (sol.trans (action_inner H)) tg ts.inv (words_blocked a (pool_short a t s) cap))

end BGT.Layers
