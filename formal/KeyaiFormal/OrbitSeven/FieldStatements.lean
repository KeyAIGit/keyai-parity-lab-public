import KeyaiFormal.OrbitSeven.PoleLoci

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def MarkingIndependent : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) {P Q : W.Point}, addOrderOf P=7 →
    (Q ∈ AddSubgroup.zmultiples P ∧ Q ≠ 0) → ∀ d : ℕ,
    OrbitSeparator W h₁ h₂ h₃ P d ↔ OrbitSeparator W h₁ h₂ h₃ Q d

def MarkingBaseChange : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    [Algebra K L] [CharZero K] [CharZero L] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (P : W.Point), addOrderOf P=7 →
    ∀ d : ℕ, OrbitSeparator (W⁄L) (by simp [h₁]) (by simp [h₂]) (by simp [h₃])
      (Point.baseChange (W':=W) K L P) d ↔ OrbitSeparator W h₁ h₂ h₃ P d

def OrderedMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [LinearOrder K] [IsStrictOrderedRing K]
    (P : W.Point), addOrderOf P=7 → ∀ d : ℕ, OrbitSeparator W h₁ h₂ h₃ P d ↔ 7 ≤ d

def RationalLineCount : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), W.a₄=0 →
    (linesAtMinimum W h₁ h₂ h₃ 3).ncard =
      ({z : K | z^2+z+1=0 ∧ ∃ x : K, x^3 = -4*W.a₆/(1+3*z) ∧
        ∃ y : K, y^2 = -4*W.a₆/(1+3*z)+W.a₆} : Set K).ncard

end OrbitSeven
