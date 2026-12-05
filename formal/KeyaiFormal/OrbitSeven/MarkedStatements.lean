import KeyaiFormal.OrbitSeven.OrbitLabels
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u

def MarkedMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (P : W.Point),
    addOrderOf P = 7 → ∀ d : ℕ, OrbitSeparator W h₁ h₂ h₃ P d ↔
      (if ordinate W P = ordinate W (2 • P) then 3 else 7) ≤ d

def NonzeroJMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) [W.IsElliptic],
    W.j ≠ 0 → ∀ P : W.Point, addOrderOf P = 7 → ∀ d : ℕ,
      OrbitSeparator W h₁ h₂ h₃ P d ↔ 7 ≤ d

end OrbitSeven
