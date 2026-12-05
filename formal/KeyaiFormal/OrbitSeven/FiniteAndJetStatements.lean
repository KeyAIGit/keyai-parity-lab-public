import KeyaiFormal.OrbitSeven.PolarLengthClassification
import KeyaiFormal.OrbitSeven.PointJetLength

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def FinitePolarDichotomy : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [Fintype W.Point] {m : ℕ} [NeZero m],
    4*m+2 < Fintype.card W.Point → ∀ (a b : Fin m → W.Point),
    Function.Injective a → Function.Injective b → (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    Disjoint (Set.range a) (Set.range b) → ∀ d : ℕ,
      (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
        FreePole.RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
        (if ∑ i, a i=∑ i, b i then m else m+1) ≤ d

def JetLengthAtMarkedPoints : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K) [DecidableEq K] {ι : Type v} [Fintype ι]
    (a : ι → W.Point), Function.Injective a → (∀ i, a i ≠ 0) → ∀ r : ι → ℕ,
    Module.Finite K (W.CoordinateRing ⧸ ∏ i, (pointIntegralIdeal W (a i))^(r i)) ∧
    Module.finrank K (W.CoordinateRing ⧸ ∏ i, (pointIntegralIdeal W (a i))^(r i)) = ∑ i,r i

end OrbitSeven
