import KeyaiFormal.OrbitSeven.OddPoleAtInfinity
import KeyaiFormal.OrbitSeven.OrbitObstruction

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)

/-- Evaluation in the actual residue field K at the given K-valued affine point. -/
noncomputable abbrev evalPoint {x y : K} (h : W.Equation x y) : W.CoordinateRing →+* K :=
  AdjoinRoot.evalEval (p := W.polynomial) h

theorem evalPoint_linear_ordinate {x y : K} (h : W.Equation x y) (a b : K) :
    evalPoint W h ((C a * X + C b) • CoordinateRing.mk W Y) = (a*x+b)*y := by
  rw [CoordinateRing.smul, map_mul]
  rw [evalPoint, AdjoinRoot.evalEval_mk, AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

/-- If three points on the same line have distinct abscissae and the same
value 1 under an odd function of pole order at most six at O, the line is horizontal. -/
theorem three_point_line_horizontal [CharZero K] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0)
    (h₃ : W.a₃ = 0) (f : W.CoordinateRing) (ho : reflectY W h₁ h₃ f = -f)
    (hd : HasPoleAtMost W h₁ h₂ h₃ f 6) {s t x₀ x₁ x₂ : K}
    (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
    (p₂ : W.Equation x₂ (s*x₂+t))
    (v₀ : evalPoint W p₀ f = 1) (v₁ : evalPoint W p₁ f = 1)
    (v₂ : evalPoint W p₂ f = 1) : s=0 := by
  obtain ⟨a,b,rfl⟩ := (odd_pole_le_six_iff W h₁ h₂ h₃ f).mp ⟨ho,hd⟩
  apply three_values_force_horizontal (a := a) (b := b) (t := t) d₀₁ d₀₂ d₁₂
  · simpa only [evalPoint_linear_ordinate, mul_comm (s*x₀+t)] using v₀
  · simpa only [evalPoint_linear_ordinate, mul_comm (s*x₁+t)] using v₁
  · simpa only [evalPoint_linear_ordinate, mul_comm (s*x₂+t)] using v₂

end OrbitSeven
