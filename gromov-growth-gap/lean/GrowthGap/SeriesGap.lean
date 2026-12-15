module
public import GrowthGap.SeriesGapStatement
public import GrowthGap.PolynomialSeries

/-! Change the alphabet to S^L to obtain a price linear in the original
generator radius. -/

@[expose] public noncomputable section
namespace BGT
open Finset Subgroup Classical
open scoped Pointwise commutatorElement

namespace Gap
variable {G : Type} [Group G] [DecidableEq G] {S : Finset G}
  {H K : Subgroup G} {m L k : ℕ}

omit [DecidableEq G] in
theorem finite_layer (h : ∃ i : ℕ, Finite ((⊤ : Subgroup H).lowerCentralSeries i)) : FiniteDown H := by
  obtain ⟨i,hi⟩ := h
  have eq : down H H i = ((⊤ : Subgroup H).lowerCentralSeries i).map H.subtype := by
    rw [← down_top,down_map,← MonoidHom.range_eq_map,Subgroup.range_subtype]
  refine ⟨i,?_⟩
  rw [eq]
  let T := (⊤ : Subgroup H).lowerCentralSeries i
  apply Finite.of_surjective (fun x : T => (⟨x.val.val,x.val,x.property,rfl⟩ : T.map H.subtype))
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

omit [DecidableEq G] in
theorem series_step (sub : H ≤ K) (h : (H.subgroupOf K).FiniteIndex ∨ ⁅K,K⁆ ≤ H)
    (a : ShortSeries S k H) (x : GeneratedInside S H) (y : GeneratedInside S K) :
    ∃ j, ShortSeries S j K := by
  rcases h with fi|der
  · have c := of_index fi
    rw [map_subgroupOf_eq_of_le sub] at c
    exact ⟨_,a.extend sub c⟩
  obtain ⟨X,xs,rfl⟩ := y
  obtain ⟨Y,ys,rfl⟩ := x
  exact ⟨_,a.abelian xs ys sub der⟩

theorem series_budget (s : Alphabet S) (hm : 1 ≤ m)
    (cap : (S^(100*L*m^3)).card < 2^m*(S^L).card) :
    Budget (S^L) 2 m m (100*m^3) := by
  have a : m ≤ m^3 := Nat.le_self_pow (by decide) m
  refine ⟨s.power _,le_rfl,hm,?_,le_rfl,by omega,?_⟩
  · rwa [← pow_mul,show L*(100*m^3) = 100*L*m^3 by ring]
  rw [show m*(2*(2*(24*m^2))+2)+1 = 96*m^3+2*m+1 by ring]
  omega

theorem series_bound (s : Alphabet S) (hm : 1 ≤ m)
    (cap : (S^(100*L*m^3)).card < 2^m*(S^L).card)
    (a : ShortSeries (S^(2*L)) k H) : PowerRank H m ∧ Virtual H := by
  rw [mul_comm 2 L,pow_mul] at a
  obtain ⟨j,hj,_,r,v⟩ := (series_budget s hm cap).lift a
  exact ⟨r.mono hj,v⟩

end Gap

open Gap

theorem polynomialSeriesGap : PolynomialSeriesGap := by
  intro G _ _ S one inv L m _ hm cap k H top bottom inside steps
  have series (i : ℕ) (hi : i ≤ k) : ∃ j, ShortSeries (S^(2*L)) j (H i) := by
    induction i with
    | zero =>
      obtain ⟨T,ts,e⟩ := inside 0 hi
      have d := finite_layer bottom
      rw [← e] at d ⊢
      exact ⟨_,.start ts d⟩
    | succ i ih =>
      have h := Nat.le_of_succ_le hi
      obtain ⟨_,a⟩ := ih h
      exact series_step (steps i hi).1 (steps i hi).2 a (inside i h) (inside _ hi)
  obtain ⟨j,a⟩ := series k le_rfl
  rw [top] at a
  obtain ⟨⟨T,_,size,f⟩,N,_,c,v⟩ := series_bound ⟨one,inv⟩ hm cap a
  exact ⟨⟨N,c.finiteIndex,v⟩,T,size,fun p hp => (f p hp).finiteIndex⟩

end BGT
