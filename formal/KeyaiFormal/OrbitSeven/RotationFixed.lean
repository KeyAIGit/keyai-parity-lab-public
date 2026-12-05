import KeyaiFormal.OrbitSeven.RotationCriterion
import KeyaiFormal.OrbitSeven.TorsionTriple

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

/-- A nonidentity cubic rotation cannot fix a point of order seven: both it and
    its double would then have abscissa zero, contradicting distinctness. -/
theorem cubeRotation_ne_self_of_seven (z : K) (hz : z^3=1) (hn : z ≠ 1)
    (P : W.Point) (hp : addOrderOf P = 7) :
    cubeRotation W h₁ h₂ h₃ h₄ z hz P ≠ P := by
  intro h
  obtain ⟨T⟩ := exists_sevenTriple W h₁ h₃ P hp
  let R := cubeRotation W h₁ h₂ h₃ h₄ z hz
  have fixed_x {x y : K} (p : W.Nonsingular x y) (hP : R (.some x y p) = .some x y p) :
      x = 0 := by
    change cubeRotation W h₁ h₂ h₃ h₄ z hz (.some x y p) = .some x y p at hP
    rw [cubeRotation_some, Point.some.injEq] at hP
    exact (mul_eq_zero.mp (show (z-1)*x = 0 by linear_combination hP.1)).resolve_left (sub_ne_zero.mpr hn)
  have f₀ : R (.some _ _ T.p₀) = .some _ _ T.p₀ := by rw [← T.eq₀]; exact h
  have f₁ : R (.some _ _ T.p₁) = .some _ _ T.p₁ := by
    rw [← T.eq₁,map_nsmul]
    exact congrArg ((2:ℕ) • ·) h
  exact T.d₀₁ ((fixed_x T.p₀ f₀).trans (fixed_x T.p₁ f₁).symm)

end OrbitSeven
