module
public import EffectiveBGT.ExplicitCorollariesStatement
public import EffectiveBGT.TotalGroup

@[expose] public noncomputable section
namespace BGT.Fixed
open scoped Pointwise
open Classical LogRank

def alphabet (c b : ℕ) := (2*b+2)^(c+1)
def degreeFactor (c b : ℕ) := (2*b+2)*(c+1) + (1 + (1+2*c + (3+2*c)*c)) + 2
def base (c b : ℕ) := (alphabet c b+1)*(degreeFactor c b)^c + b + 1
def exponent (c b d : ℕ) := 12^d * base c b
def price (c : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, m => price c d (4*m) * (16*(10*m+c+10)^2)

def param (k : ℕ) := 64^(2*exponent (k^261) (k^7) (k^261))
def scale (k : ℕ) := 2*(start k (param k) (k^261))^2
def length (k : ℕ) := 4 * (price (k^261) (k^261) (1000*scale k) * (4*scale k)) * 4
def steps (k : ℕ) := 300*(depth k+1)+k*length k+1
def loss (k : ℕ) := 2^(k^529) * (2^((param k)^260))^(steps k+1)
def count (k : ℕ) := k^length k * loss k
def threshold (k : ℕ) := (2*k^4)^2 * count ((2*k^4)^6)
def minimumRadius (d : ℝ) :=
  let p := growthParam d
  max 16 ((5 * count p * (2 * length p))^2)

def LogRankProgression : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ P ⊆ A^length k ∧
        A.card ≤ loss k * P.card ∧ 2^r ≤ ⌊K⌋₊^2 ∧
        CosetNormal (Global.total G) P r r ((4:ℝ)^r)

def LogRankSubgroup : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k : ℕ := max 2 ⌈K⌉₊
    ∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G),
      (1:G) ∈ A → (∀ x ∈ A, x⁻¹ ∈ A) →
      (∃ X : Finset G, X ⊆ A^3 ∧ (X.card:ℝ) ≤ K ∧ A^2 ⊆ X*A) →
      ∃ (U : Subgroup G) (I : Subgroup U) (_ : I.Normal),
        Finite I ∧ (I.map U.subtype : Set G) ⊆ (↑(A^length k) : Set G) ∧
        (∃ T : Finset G, T ⊆ A^length k ∧ Subgroup.closure (T:Set G) = U) ∧
        (∃ _ : Group.IsNilpotent (U ⧸ I),
          2^Group.nilpotencyClass (U ⧸ I) ≤ ⌊K⌋₊^2) ∧
        (∃ T : Finset (U ⧸ I), 2^T.card ≤ ⌊K⌋₊^2 ∧
          Subgroup.closure (T:Set (U ⧸ I)) = ⊤) ∧
        (A.image (QuotientGroup.mk (s := U))).card ≤ count k

def ExplicitDoubling : Prop :=
  ∀ K : ℝ, 1 ≤ K →
    let k := max 2 ⌈K⌉₊
    let M := threshold k
    ∀ (G : Type) [Group G] [DecidableEq G] (A S : Finset G),
      A.Nonempty → ((A*A).card:ℝ) ≤ K * A.card →
      (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S^M ⊆ A →
      Structure (Subgroup.closure (S:Set G)) M ((2*k^4)^12) Set.univ

def ExplicitGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d * S.card →
    Structure G (count (growthParam d)) (2^⌊30*d⌋₊) (↑(S^r))

def ExplicitAbsoluteGrowth : Prop :=
  ∀ d : ℝ, 0 < d → ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
    (1:G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S:Set G) = ⊤ →
    ∀ r : ℕ, minimumRadius d ≤ r → ((S^r).card:ℝ) ≤ (r:ℝ)^d →
    ∃ (H : Subgroup G) (_ : Group.IsNilpotent H), H.FiniteIndex ∧
      H.index ≤ (count (growthParam d)).factorial * (⌊(r:ℝ)^d⌋₊).factorial ∧
      Group.nilpotencyClass H ≤ ⌊30*d⌋₊ + 1

def ExplicitMargulis : Prop :=
  ∀ (X : Type) [MetricSpace X] (G : Type) [Group G] [MulAction G X],
    (∀ g : G, Isometry (fun y : X => g • y)) →
    ∀ K : ℕ, 1 ≤ K →
      (∀ y : X, ∃ F : Finset X, F.card ≤ K ∧
        Metric.ball y 4 ⊆ ⋃ z ∈ F, Metric.ball z 1) →
      ∀ x : X, (∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite) →
        let k := max 2 K
        let M := threshold k
        Structure (Subgroup.closure {g : G | dist (g • x) x < 2/(M:ℝ)})
          M ((2*k^4)^12) Set.univ

end BGT.Fixed
