import KeyaiFormal.OrbitSeven.ArbitraryGroupMinimum

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
universe u

def ArbitraryGroupPoleMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) {m : ℕ} [NeZero m]
    (a b : Fin m → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∀ d : ℕ, (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
      (if ∑ i, a i = ∑ i, b i then m else m+1) ≤ d

def ArbitraryGroupFieldMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (_ : W.a₁=0) (_ : W.a₂=0) (_ : W.a₃=0) [W.IsElliptic] {m : ℕ} [NeZero m]
    (a b : Fin m → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∀ d : ℕ, (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
      (if ∑ i, a i = ∑ i, b i then m else m+1) ≤ d

def ArbitraryGroupJointWitness : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [W.IsElliptic] {m : ℕ} [NeZero m]
    (a b : Fin m → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    let k := if ∑ i, a i = ∑ i, b i then m else m+1
    ∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField = (k:Cardinal)

end OrbitSeven
