import KeyaiFormal.OrbitSeven.NormalFieldDichotomy
import KeyaiFormal.OrbitSeven.WeightedProjective

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors BigOperators
namespace OrbitSeven
open FreePole InfinityChart
universe u v w


def NormalFieldMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [IsIntegrallyClosed W.CoordinateRing]
    (_ : W.a₁=0) (_ : W.a₂=0) (_ : W.a₃=0) [Infinite W.Point]
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point) (_ : Function.Injective a)
    (_ : Function.Injective b) (_ : ∀ i, a i ≠ 0) (_ : ∀ i, b i ≠ 0)
    (_ : Disjoint (Set.range a) (Set.range b)) (d : ℕ),
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
       (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d

def WeightedProjectiveDivisor : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] (a : ι → W.Point) (b : κ → W.Point)
    (_ : Function.Injective a) (_ : Function.Injective b)
    (_ : ∀ i,a i≠0) (_ : ∀ i,b i≠0) (_ : Disjoint (Set.range a) (Set.range b))
    (w : ι → ℕ) (s : κ → ℕ),
    (∃ F : W.FunctionFieldˣ, denominatorIdeal W (F:W.FunctionField) = ∏ j, (pointIntegralIdeal W (b j))^(s j) ∧
      denominatorIdeal W (F:W.FunctionField)⁻¹ = ∏ i, (pointIntegralIdeal W (a i))^(w i) ∧
      ∃ (g : (Germ W.a₄ W.a₆)ˣ) (u v : W.CoordinateRing), v ≠ 0 ∧
        IsUnit (restrictAffine W h₁ h₂ h₃ v) ∧
        algebraMap _ _ u = (F:W.FunctionField) * algebraMap W.CoordinateRing W.FunctionField v ∧
        incl _ _ (g:_) * restrictAffine W h₁ h₂ h₃ v = restrictAffine W h₁ h₂ h₃ u) ↔
      (∑ i,w i=∑ j,s j) ∧ (∑ i,w i • a i = ∑ j,s j • b j)

end OrbitSeven
