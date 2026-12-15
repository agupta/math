module
public import GrowthGap.FiniteSections

/-! Every prime-power part of an element order is bounded by the
degree of a faithful permutation action. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Classical

variable {G : Type} [Group G] {s b p n : ℕ}

theorem core_detects (H : Subgroup G) (core : H.normalCore = ⊥) : Detected G H.index := by
  intro x ne
  have move : ¬∀ y : G, y*x*y⁻¹ ∈ H :=
    fun h => ne (mem_bot.mp (core ▸ (show x ∈ H.normalCore from h)))
  obtain ⟨y,h⟩ := not_forall.mp move
  exact ⟨H.comap (MulAut.conj y).toMonoidHom,
    (H.index_comap_of_surjective (MulAut.conj y).surjective).le,h⟩

variable [Finite G]

theorem Detected.part (d : Detected G s) (sp : 1 ≤ s) (a : p.Prime)
    {x : G} (e : orderOf x = p^n) : p^n ≤ s := by
  cases n with
  | zero => rwa [pow_zero]
  | succ n =>
    have ne : x^(p^n) ≠ 1 := by
      intro h
      have le := Nat.le_of_dvd (pow_pos a.pos n) (orderOf_dvd_iff_pow_eq_one.mpr h)
      exact (Nat.pow_lt_pow_right a.one_lt (Nat.lt_succ_self n)).not_ge (e ▸ le)
    obtain ⟨H,lt,out⟩ := d _ ne
    let J := H.subgroupOf (zpowers x)
    have dvd : J.index ∣ p^(n+1) :=
      dvd_of_mul_right_eq _ (J.index_mul_card.trans ((Nat.card_zpowers x).trans e))
    obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow a).mp dvd
    by_cases large : i = n+1
    · rw [← large,← eq]
      exact (index_le H (zpowers x)).trans lt
    have le : i ≤ n := by omega
    let y : zpowers x := ⟨x,mem_zpowers x⟩
    have h : x^J.index ∈ H := J.pow_index_mem y
    have mem := H.pow_mem h (p^(n-i))
    rw [eq,← pow_mul,← pow_add,Nat.add_sub_of_le le] at mem
    exact (out mem).elim

theorem Detected.orders (d : Detected G s) (sp : 1 ≤ s) (h : SmallSections G b)
    (g : G) : orderOf g ≤ s^b := by
  let L := (orderOf g).primeFactors
  have nz := (orderOf_pos g).ne'
  have le : L ⊆ Icc 1 b := by
    intro p hp
    obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨u.pos,h.prime u v⟩
  have sz : L.card ≤ b := (card_le_card le).trans (by simp)
  have size (p : ℕ) (hp : p ∈ L) : p^(orderOf g).factorization p ≤ s :=
    d.part sp (Nat.mem_primeFactors.mp hp).1
      (orderOf_pow_orderOf_div nz (Nat.ordProj_dvd (orderOf g) p))
  calc
    orderOf g = ∏ p ∈ L, p^(orderOf g).factorization p :=
      (Nat.prod_factorization_pow_eq_self nz).symm
    _ ≤ ∏ _p ∈ L, s := prod_le_prod size
    _ = s^L.card := prod_const _
    _ ≤ s^b := Nat.pow_le_pow_right sp sz

end BGT.Diameter
