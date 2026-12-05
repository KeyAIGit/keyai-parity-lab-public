import KeyaiFormal.Statements
/-! The elliptic-curve slope cocycle and its coboundary on a finite group. -/

namespace KeyaiFormal

open Finset WeierstrassCurve

def slopeCocycle {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F) :
    W.toAffine.Point → W.toAffine.Point → F
  | .some x₁ y₁ _, .some x₂ y₂ _ => W.toAffine.slope x₁ x₂ y₁ y₂
  | _, _ => 0

noncomputable def zetaE {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    [Fintype W.toAffine.Point] (P : W.toAffine.Point) : F :=
  -(Fintype.card W.toAffine.Point : F)⁻¹ * ∑ R, slopeCocycle W P R

def SlopeCocycle : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF]
    (P Q R : W.toAffine.Point),
      slopeCocycle W P Q + slopeCocycle W (P + Q) R =
          slopeCocycle W Q R + slopeCocycle W P (Q + R) ∧
        slopeCocycle W P Q = slopeCocycle W Q P ∧ slopeCocycle W 0 Q = 0

def ZetaCoboundary : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF]
    [Fintype W.toAffine.Point], (Fintype.card W.toAffine.Point : F) ≠ 0 →
      (∀ P Q, zetaE W (P + Q) = zetaE W P + zetaE W Q + slopeCocycle W P Q) ∧
      (∀ z : W.toAffine.Point → F,
        (∀ P Q, z (P + Q) = z P + z Q + slopeCocycle W P Q) → z = zetaE W) ∧
      zetaE W 0 = 0 ∧ (∀ P, zetaE W (-P) = -zetaE W P) ∧ (∑ P, zetaE W P) = 0 ∧
      (∀ Q, zetaE W Q = -(Fintype.card W.toAffine.Point : F)⁻¹ *
        ∑ i ∈ range (Fintype.card W.toAffine.Point), slopeCocycle W (i • Q) Q)

end KeyaiFormal
