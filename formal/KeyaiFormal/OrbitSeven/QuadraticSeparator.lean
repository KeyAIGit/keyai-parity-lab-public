import KeyaiFormal.OrbitSeven.OddValues
import KeyaiFormal.OrbitSeven.QuadraticInterpolation

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

private theorem eval_ordinate_multiple {x y : K} (p : W.Equation x y) (q : K[X]) :
    evalPoint W p (q • CoordinateRing.mk W Y) = q.eval x * y := by
  rw [CoordinateRing.smul, map_mul]
  rw [evalPoint, AdjoinRoot.evalEval_mk, AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

/-- Interpolating the three inverse ordinates produces a single affine-regular
function with the required six values and pole order at most seven at infinity. -/
theorem exists_quadratic_separator {x₀ x₁ x₂ y₀ y₁ y₂ : K}
    (p₀ : W.Equation x₀ y₀) (p₁ : W.Equation x₁ y₁) (p₂ : W.Equation x₂ y₂)
    (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (n₀ : y₀ ≠ 0) (n₁ : y₁ ≠ 0) (n₂ : y₂ ≠ 0) :
    ∃ f : W.CoordinateRing, HasPoleAtMost W h₁ h₂ h₃ f 7 ∧
      evalPoint W p₀ f = 1 ∧ evalPoint W p₁ f = 1 ∧ evalPoint W p₂ f = 1 ∧
      evalPoint W (oppositeEquation W h₁ h₃ p₀) f = -1 ∧
      evalPoint W (oppositeEquation W h₁ h₃ p₁) f = -1 ∧
      evalPoint W (oppositeEquation W h₁ h₃ p₂) f = -1 := by
  obtain ⟨q, degreeBound, v₀, v₁, v₂⟩ :=
    exists_quadratic_interpolant d₀₁ d₀₂ d₁₂ y₀⁻¹ y₁⁻¹ y₂⁻¹
  have hq : q ≠ 0 := by
    rintro rfl
    exact inv_ne_zero n₀ (by simpa only [Polynomial.eval_zero] using v₀.symm)
  refine ⟨q • CoordinateRing.mk W Y, (poleBound_pure_iff W h₁ h₂ h₃ hq 7).mpr (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [eval_ordinate_multiple]
  all_goals simp [v₀, v₁, v₂, n₀, n₁, n₂]

end OrbitSeven
