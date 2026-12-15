module
public import GrowthGap.FiniteSeparate

/-! Diameters of soluble groups and the passage back through a quotient. -/

@[expose] public noncomputable section
namespace BGT.Diameter
open Finset Subgroup Forest Gap Walks Classical
open scoped Pointwise

variable {G F : Type} [Group G] [Group F] {m i j l r E : ℕ}

def Cayley (G : Type) [Group G] (r : ℕ) :=
  ∀ [DecidableEq G] (S : Finset G), Alphabet S → gen S = ⊤ → ∀ x : G, x ∈ S^r

def Orders (G : Type) [Group G] (E : ℕ) := ∀ x : G, orderOf x ≤ E

theorem Orders.pos (o : Orders G E) : 1 ≤ E :=
  (show 1 ≤ orderOf (1 : G) by simp).trans (o _)

theorem Orders.sub (o : Orders G E) (H : Subgroup G) : Orders H E :=
  fun x => (Subgroup.orderOf_coe x).ge.trans (o x.val)

theorem Orders.image [Finite G] (o : Orders G E) {q : G →* F} (sur : Function.Surjective q) :
    Orders F E := by
  intro x
  obtain ⟨y,rfl⟩ := sur x
  exact (Nat.le_of_dvd (orderOf_pos y) (orderOf_map_dvd q y)).trans (o y)

theorem pos_of_cap [Finite G] (cap : Nat.card G < 2^m) : 1 ≤ m := by
  by_contra v
  rw [show m = 0 by omega,pow_zero] at cap
  exact (show 1 ≤ Nat.card G from Nat.card_pos).not_gt cap

theorem Cayley.mono (d : Cayley G i) (le : i ≤ j) : Cayley G j :=
  fun S s top x => s.pad (d S s top x) le

theorem chain_diameter [Finite G] {S : Finset G} [DecidableEq G]
    (s : Alphabet S) (cap : Nat.card G < 2^m) (o : Orders G E)
    (chain : ShortChain (S^l) (⊤ : Subgroup G)) (x : G) : x ∈ S^(l*E*(m+1)) :=
  chain.diameter s (fun y _ => ⟨_,orderOf_pos y,o y,pow_orderOf_eq_one y⟩) o.pos
    le_rfl ((count _).trans_lt cap) x (mem_top _)

theorem soluble [Finite G] (sol : Group.IsSolvable G) (cap : Nat.card G < 2^m) (o : Orders G E) :
    Cayley G (Layers.length m*E*(m+1)) := by
  intro _ S s top
  have v : Layers.Slow S m := ⟨s,top,pos_of_cap cap,(count _).trans_lt cap⟩
  apply chain_diameter s cap o
  let D := Subgroup.derivedSeries G (Layers.limit m)
  have incl (n : ℕ) : D ≤ Subgroup.derivedSeries G n := by
    induction n with
    | zero => exact le_top
    | succ n ih => exact v.perfect.ge.trans (commutator_mono ih ih)
  obtain ⟨n,e⟩ := sol.solvable
  have z : D = ⊥ := eq_bot_iff.mpr ((incl n).trans e.le)
  have b : ShortChain (S^Layers.length m) D := by
    rw [z]
    exact .start (fun x hx => (mem_bot.mp hx).symm ▸ one_mem_pow s.unit)
  have climb (i : ℕ) (le : i ≤ Layers.limit m)
      (start : ShortChain (S^Layers.length m) (Subgroup.derivedSeries G i)) :
      ShortChain (S^Layers.length m) (⊤ : Subgroup G) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have lo := Nat.le_of_succ_le le
      obtain ⟨X,_,xs,u⟩ := v.short lo
      obtain ⟨Y,_,ys,w⟩ := v.short le
      rw [← w] at start
      apply ih lo
      rw [← u]
      exact start.abelian xs ys (by rw [u,w]; exact Subgroup.derivedSeries_antitone G (Nat.le_succ i))
        (by rw [u,w,Subgroup.derivedSeries_succ])
  exact climb _ le_rfl b

theorem Cayley.of_node [Finite G] [DecidableEq G] {S : Finset G} {H : Subgroup G}
    (d : Cayley H r) (node : Node S i H) {x : G} (hx : x ∈ H) : x ∈ S^(i*r) := by
  obtain ⟨Y,y,top,_,sub⟩ := node.inside
    ((count _).trans_lt (Nat.lt_two_pow_self (n := Nat.card G))) (n := r)
  have t : x ∈ (Y^r).image H.subtype := mem_image.mpr ⟨⟨x,hx⟩,d Y y top _,rfl⟩
  rw [image_pow] at t
  exact flatten sub t

theorem Cayley.cover [DecidableEq G] {S : Finset G} (s : Alphabet S) (top : gen S = ⊤)
    {q : G →* F} (sur : Function.Surjective q) (d : Cayley F r) :
    ShortCover (S^r) q.ker (gen S) := by
  have onto : gen (S.image q) = ⊤ := by
    rw [gen_image,top,← MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr sur]
  intro x _
  have mem := d _ (alpha_image q s) onto (q x)
  rw [← image_pow] at mem
  obtain ⟨y,hy,eq⟩ := mem_image.mp mem
  exact ⟨y,hy,q.eq_iff.mp eq.symm⟩

theorem Cayley.extension [Finite G] {q : G →* F} (sur : Function.Surjective q)
    (d : Cayley F r) (a : Cayley q.ker i) : Cayley G (r+(2*r+1)*i) := by
  intro _ S s top x
  have c := d.cover s top sur
  obtain ⟨Y,sub,y,e⟩ := c.schreier s (by rw [top]; exact le_top)
  obtain ⟨z,hz,h⟩ := c x (by rw [top]; trivial)
  have node : Node S (2*r+1) q.ker := ⟨inferInstance,Y,y,sub,e⟩
  simpa only [mul_inv_cancel_left] using mem_power hz (a.of_node node h)

end BGT.Diameter
