module
public import GrowthGap.CosetGrowth
public import GrowthGap.GapLift

/-! A cyclic extension at polynomial cost. There is no bound on
the index of the nilpotent subgroup or the lengths of its generators. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Classical Finset Characters
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G] {S Y : Finset G} {g : G}
  {m L r R : ℕ}

theorem polynomial_cyclic (s : Alphabet S) (lo : 2 ≤ L) (hr : 0 < r)
    (ys : Y ⊆ S^L) (gs : g ∈ S^L) (norm : g ∈ (Subgroup.normalizer (gen Y)))
    (rank : PowerRank (gen Y) r) (v : Virtual (gen Y))
    (cap : (S^R).card < 2^m*S.card) (room : m*(2*(L*(24*r^2))+L)+1 ≤ R) :
    Virtual (extendBy (gen Y) g) := by
  let := gen_fg Y
  obtain ⟨N,sub,fi,nil,n⟩ := invariant_virtual v norm
  let := fi.fg sub
  obtain ⟨F,inc,sz,p,hp,test⟩ := rank.detecting sub fi
  have inj := eval_inj inc hp test
  rcases alternative (turn n) (eval inc) inj hr (by rwa [Fintype.card_coe]) with
    ⟨_,_,pos,unip⟩|more
  · obtain ⟨t,ht,good⟩ := power_nilpotent n nil pos unip
    have cov : Covers (extendBy N (g^t)) (gen Y) := fi.mono (base_le _ _)
    exact ⟨_,extend_le (sub.trans (base_le _ _))
      ((extendBy (gen Y) g).pow_mem (extension_mem _ _) _),
      cov.cyclic norm ht (extension_mem _ _),good⟩
  obtain ⟨w⟩ := more
  have a := (Subgroup.normalizer ((gen Y) : Set G)).pow_mem norm (24*r^2)
  obtain ⟨u⟩ := w.accelerate
  obtain ⟨gain⟩ := u.discrepancy fi sub a
  have lb := gain.growth a s (repeated gs (24*r^2)) lo ys rfl m
  exact (cap.not_ge (lb.trans (card_le_card (pow_subset_pow_right s.unit room)))).elim

end BGT.Gap
