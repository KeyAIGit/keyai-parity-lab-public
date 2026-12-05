import KeyaiFormal.OrbitSeven.UnequalSumUpper

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def EqualGroupSumMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K),
    W.a₁=0 → W.a₂=0 → W.a₃=0 → ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    (a b : ι → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∑ i, a i=∑ i, b i → ∀ d : ℕ,
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔ Fintype.card ι ≤ d

def AtMostOneExtra : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K),
    W.a₁=0 → W.a₂=0 → W.a₃=0 → ∀ [Infinite W.Point] {m : ℕ} [NeZero m] (a b : Fin m → W.Point),
    Function.Injective a → Function.Injective b → (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
    Disjoint (Set.range a) (Set.range b) →
    ∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ ((m+1 : ℕ) : Cardinal)

end OrbitSeven
