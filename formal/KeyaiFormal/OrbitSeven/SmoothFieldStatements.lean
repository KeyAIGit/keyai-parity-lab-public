import KeyaiFormal.OrbitSeven.SmoothFieldDichotomy

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u
def SmoothFieldMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic]
    (_ : W.a₁=0) (_ : W.a₂=0) (_ : W.a₃=0) [Infinite W.Point]
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point) (_ : Function.Injective a)
    (_ : Function.Injective b) (_ : ∀ i, a i ≠ 0) (_ : ∀ i, b i ≠ 0)
    (_ : Disjoint (Set.range a) (Set.range b)) (d : ℕ),
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
       (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d

end OrbitSeven
