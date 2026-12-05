import KeyaiFormal.OrbitSeven.ThreePoints

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)

/-- Projection to the odd part on a Weierstrass model with negation (x,y) ↦ (x,-y). -/
def oddPart (f : W.CoordinateRing) : W.CoordinateRing :=
  C ((2 : K)⁻¹) • (f - reflectY W h₁ h₃ f)

theorem reflectY_involutive (f : W.CoordinateRing) :
    reflectY W h₁ h₃ (reflectY W h₁ h₃ f) = f := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  rw [reflectY_on_basis, map_sub, map_smul, map_smul, map_one, reflectY_ordinate,
    smul_neg, sub_neg_eq_add]

theorem oddPart_is_odd (f : W.CoordinateRing) :
    reflectY W h₁ h₃ (oddPart W h₁ h₃ f) = -oddPart W h₁ h₃ f := by
  rw [oddPart, map_smul, map_sub, reflectY_involutive, ← smul_neg, neg_sub]

include h₁ h₃ in
theorem oppositeEquation {x y : K} (P : W.Equation x y) : W.Equation x (-y) := by
  rw [Affine.equation_iff] at P ⊢
  simpa [h₁,h₃] using P

private theorem evalPoint_smul {x y : K} (P : W.Equation x y) (p : K[X])
    (f : W.CoordinateRing) : evalPoint W P (p • f) = p.eval x * evalPoint W P f := by
  rw [CoordinateRing.smul, map_mul]
  congr 1
  rw [evalPoint, AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

theorem evalPoint_reflectY {x y : K} (P : W.Equation x y) (f : W.CoordinateRing) :
    evalPoint W P (reflectY W h₁ h₃ f) =
      evalPoint W (oppositeEquation W h₁ h₃ P) f := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  rw [reflectY_on_basis, map_sub, map_add]
  simp only [evalPoint_smul, map_one, mul_one, evalPoint, AdjoinRoot.evalEval_mk,
    Polynomial.evalEval, Polynomial.eval_X, Polynomial.eval_C, mul_neg, sub_eq_add_neg]

theorem evalPoint_oddPart {x y : K} (P : W.Equation x y) (f : W.CoordinateRing) :
    evalPoint W P (oddPart W h₁ h₃ f) =
      (2 : K)⁻¹ * (evalPoint W P f - evalPoint W (oppositeEquation W h₁ h₃ P) f) := by
  rw [oddPart, evalPoint_smul, map_sub, evalPoint_reflectY, Polynomial.eval_C]

/-- The projection preserves both prescribed values on each pair of opposite points. -/
theorem evalPoint_oddPart_pair [CharZero K] {x y : K} (P : W.Equation x y)
    (f : W.CoordinateRing) (v : evalPoint W P f = 1)
    (vneg : evalPoint W (oppositeEquation W h₁ h₃ P) f = -1) :
    evalPoint W P (oddPart W h₁ h₃ f) = 1 ∧
      evalPoint W (oppositeEquation W h₁ h₃ P) (oddPart W h₁ h₃ f) = -1 := by
  constructor
  · rw [evalPoint_oddPart, v, vneg]
    norm_num
  · rw [← evalPoint_reflectY W h₁ h₃ P, oddPart_is_odd, map_neg, evalPoint_oddPart, v, vneg]
    norm_num

end OrbitSeven
