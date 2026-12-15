module
public import GrowthGap.SquareActive

/-! A rank bound linear in the entropy increment, with two levels
of precision. The stronger estimate uses the active law only. -/

@[expose] public noncomputable section
namespace BGT.Gap.Squared
open Finset Walks
open scoped Pointwise

variable {G ι : Type} [Group G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
  {S T : Finset G} {n D i : ℕ}

set_option exponentiation.threshold 1000000000

theorem Scale.walk_room (h : Scale n D) : D^2*window D ≤ radius D := by
  rw [window,ceiling,← pow_mul,← pow_add]
  exact h.radius_room (by decide)

theorem Ready.mixed_fine (v : Ready S n D) (hi : i ≤ endIndex n)
    (sub : T ⊆ S^(D^2)) (B : Choice T)
    (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
      (D*speed i) (precision D i)) (bal : O.Controlled (2*blockSize D i) shareRate D) :
    ∃ Z : Fine O B.law (n^400) (ambientError D) (activeError D i), Z.Q.rank ≤ rank n := by
  have h := v.h
  let P := B.law.blend (ambient v.s) i
  have a : 145 ≤ 96*D*speed i^2 := by
    have q := mul_le_mul_of_nonneg_left (one_le_pow₀ (speed_ge i) (n := 2)) h.rdp.le
    linarith only [q,h.rlarge]
  have rd : 2*rank n ≤ n^400 := (Nat.mul_le_mul h.nt Scale.rn).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right h.np (by decide))
  have rb := (Nat.pow_le_pow_left (Scale.rn.trans h.nd) 3).trans
    (Nat.pow_le_pow_right h.dp (by decide : 3 ≤ 500))
  have vol : (P.dom^(window D)).card ≤ 2^(n^2)*P.dom.card :=
    (card_le_card (flatten_le v.s.unit (h.blend_short v.s sub B i) h.walk_room)).trans
      (v.relative le_rfl P.nonempty)
  apply O.linear_rank (Law.blend_dominated _ _ _) (Law.blend_symm B.sym (ambient_symm _) _)
    P.nonempty Subset.rfl h.rp rd (h.block_pos i) h.bp rb (h.mixed_room hi) vol h.scale_bits
      bal.share (h.mixed_drift i) (h.mixed_width i) (by unfold ambientError; positivity)
  · intro s hs
    apply h.error_ambient i
    apply (O.triangleScore_err _ _ _).trans
    rcases mem_union.mp hs with e|e
    · exact (bal.active s e).trans a
    exact bal.ambient _ e
  intro s hs
  exact h.error_active i ((O.triangleScore_err _ _ _).trans (bal.active s hs))

theorem Ready.mixed (v : Ready S n D) (t : Alphabet T) (inc : T ⊆ S^(D^2))
    (bad : ¬Contained S T D) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : ℕ), i < endIndex n ∧
    ∃ (B : Choice T) (O : Orbit (B.law.blend (ambient v.s) i) ι (window D)
        (D*speed i) (precision D i)) (Z : Fine O B.law (n^400) (ambientError D) (activeError D i)),
      O.Controlled (2*blockSize D i) shareRate D ∧ Z.Q.rank ≤ rank n := by
  obtain ⟨V,lo,hi,db⟩ := v.cutoff
  obtain ⟨x,hx,out⟩ := Finset.not_subset.mp bad
  have outside : x ∉ S^(4*V) := fun hx => out (v.s.pad hx (Nat.mul_le_mul_left _ hi))
  obtain ⟨ι,f,d,i,lim,B,O,b⟩ := v.activate_at t inc lo hi db v.h.far_speed hx outside
  obtain ⟨Z,rk⟩ := v.mixed_fine lim.le inc B O b
  exact ⟨ι,f,d,i,lim,B,O,Z,b,rk⟩

end BGT.Gap.Squared
