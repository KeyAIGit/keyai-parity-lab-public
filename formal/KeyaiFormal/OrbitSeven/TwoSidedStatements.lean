import KeyaiFormal.OrbitSeven.TwoSidedInterpolation

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def TwoSidedMinimum : Prop :=
  ∀ {K : Type u} {ι : Type v} [Field K] [DecidableEq ι] [DecidableEq K] [CharZero K]
    (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (s : Finset ι) (x y a b : ι → K) (p : ∀ i, W.Equation (x i) (y i)),
    Set.InjOn x s → ∀ d : ℕ,
    TwoSidedSeparator W h₁ h₂ h₃ s p a b d ↔
      (∀ i ∈ s, y i=0 → a i=b i) ∧
      2 • (Lagrange.interpolate s x (fun i => (a i+b i)/2)).degree ≤ (d:WithBot ℕ) ∧
      2 • (Lagrange.interpolate (s.filter (fun i => y i≠0)) x
        (fun i => (a i-b i)/(2*y i))).degree + 3 ≤ (d:WithBot ℕ)

end OrbitSeven
