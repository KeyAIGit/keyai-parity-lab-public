import KeyaiFormal.OrbitSeven.PolarLengthClassification
import KeyaiFormal.OrbitSeven.SingularCounterexample

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def SimultaneouslySharp : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) {ι : Type v} [Fintype ι] [Nonempty ι]
    (a b : ι → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∑ i, a i = ∑ i, b i →
    ∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      FreePole.RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F (Fintype.card ι) ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField = (Fintype.card ι : Cardinal)

def PolarDichotomy : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [Infinite W.Point] {m : ℕ} [NeZero m]
    (a b : Fin m → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∀ d : ℕ, (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      FreePole.RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
      (if ∑ i, a i=∑ i, b i then m else m+1) ≤ d

open SingularCounterexample in
def CuspFibreExample : Prop :=
  posPoint ≠ negPoint ∧ FreePole.HasFiniteValue cusp parameter 1 posPoint ∧
    FreePole.HasFiniteValue cusp parameter (-1) negPoint ∧
    Module.rank (IntermediateField.adjoin ℚ {parameter}) cusp.FunctionField = 1

end OrbitSeven
