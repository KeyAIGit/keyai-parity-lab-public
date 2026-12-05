import KeyaiFormal.OrbitSeven.OddValues
import KeyaiFormal.OrbitSeven.TripleSeparation

/- Public statements about exact pole order and separation on a short
   Weierstrass model. The pole test means extension to the local ring at infinity. -/
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
universe u

def RationalOddNormalForm : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) [CharZero K] (F : W.FunctionField),
    (RegularOnAffineChart W F ∧ ∀ f : W.CoordinateRing, algebraMap _ _ f = F →
      reflectY W h₁ h₃ f = -f ∧ HasPoleAtMost W h₁ h₂ h₃ f 6) ↔
      ∃ a b : K, algebraMap W.CoordinateRing W.FunctionField
        ((C a * X + C b) • CoordinateRing.mk W Y) = F

def OddProjectionBound : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (f : W.CoordinateRing) (d : ℕ),
    HasPoleAtMost W h₁ h₂ h₃ f d → HasPoleAtMost W h₁ h₂ h₃ (oddPart W h₁ h₃ f) d

def SeparatorLineHorizontal : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) [CharZero K] (f : W.CoordinateRing),
    HasPoleAtMost W h₁ h₂ h₃ f 6 →
    ∀ {s t x₀ x₁ x₂ : K}, x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
    ∀ (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
      (p₂ : W.Equation x₂ (s*x₂+t)),
      evalPoint W p₀ f = 1 → evalPoint W p₁ f = 1 → evalPoint W p₂ f = 1 →
      evalPoint W (oppositeEquation W h₁ h₃ p₀) f = -1 →
      evalPoint W (oppositeEquation W h₁ h₃ p₁) f = -1 →
      evalPoint W (oppositeEquation W h₁ h₃ p₂) f = -1 → s = 0

/-- The bound is attained precisely when the two sets of labels are compatible. -/
def ExactSeven : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) [CharZero K]
    {s t x₀ x₁ x₂ : K}, s ≠ 0 → x₀ ≠ x₁ → x₀ ≠ x₂ → x₁ ≠ x₂ →
    ∀ (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
      (p₂ : W.Equation x₂ (s*x₂+t)) (d : ℕ),
      SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ d ↔
        s*x₀+t ≠ 0 ∧ s*x₁+t ≠ 0 ∧ s*x₂+t ≠ 0 ∧ 7 ≤ d

end OrbitSeven
