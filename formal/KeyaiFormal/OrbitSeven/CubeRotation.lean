import KeyaiFormal.OrbitSeven.HorizontalCM

/-! The cubic symmetry of a short elliptic curve y²=x³+b, on the actual group of points. -/
open WeierstrassCurve
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K]
variable (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

omit [DecidableEq K] in
private theorem cube_ne_zero {z : K} (hz : z^3=1) : z≠0 := by
  rintro rfl
  simp at hz

omit [DecidableEq K] in
private theorem cube_sq_inv {z : K} (hz : z^3=1) : z⁻¹=z^2 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination hz

include h₁ h₂ h₃ h₄ in
omit [DecidableEq K] in
private theorem rotatedNonsingular {x y : K} (p : W.Nonsingular x y) {z : K} (hz : z^3=1) :
    W.Nonsingular (z*x) y := by
  apply W.equation_iff_nonsingular.mp
  rw [W.equation_iff]
  simpa [h₁,h₂,h₃,h₄,mul_pow,hz] using (W.equation_iff x y).mp p.1

def rotatePoint (z : K) (hz : z^3=1) : W.Point → W.Point
  | .zero => .zero
  | .some _ _ h => .some _ _ (rotatedNonsingular W h₁ h₂ h₃ h₄ h hz)

include h₁ h₂ h₃ h₄ in
omit [W.IsElliptic] in
private theorem rotated_slope (x x' y y' z : K) (hz : z^3=1) :
    W.slope (z*x) (z*x') y y' = z^2 * W.slope x x' y y' := by
  have hz₀ := cube_ne_zero hz
  by_cases hx : x=x'
  · subst x'
    by_cases hy : y=W.negY x y'
    · have hy' : y=W.negY (z*x) y' := by simpa [Affine.negY,h₁,h₃] using hy
      rw [Affine.slope_of_Y_eq rfl hy,Affine.slope_of_Y_eq rfl hy',mul_zero]
    · have hy' : y ≠ W.negY (z*x) y' := by simpa [Affine.negY,h₁,h₃] using hy
      rw [Affine.slope_of_Y_ne rfl hy,Affine.slope_of_Y_ne rfl hy']
      simp only [h₁,h₂,h₃,h₄,Affine.negY,mul_zero,zero_mul,add_zero,sub_zero,div_eq_mul_inv]
      ring
  · have hx' : z*x ≠ z*x' := fun h => hx (mul_left_cancel₀ hz₀ h)
    rw [Affine.slope_of_X_ne hx',Affine.slope_of_X_ne hx, ← mul_sub,div_eq_mul_inv,
      div_eq_mul_inv,mul_inv_rev,cube_sq_inv hz]
    ring

include h₁ h₂ in
omit [DecidableEq K] [W.IsElliptic] in
private theorem rotated_addX (x x' m z : K) (hz : z^3=1) :
    W.addX (z*x) (z*x') (z^2*m) = z*W.addX x x' m := by
  simp only [Affine.addX,h₁,h₂,zero_mul,add_zero,sub_zero]
  linear_combination z*m^2*hz

include h₁ h₂ h₃ in
omit [DecidableEq K] [W.IsElliptic] in
private theorem rotated_addY (x x' y m z : K) (hz : z^3=1) :
    W.addY (z*x) (z*x') y (z^2*m) = W.addY x x' y m := by
  simp only [Affine.addY,Affine.negY,h₁,h₃,zero_mul,sub_zero,Affine.negAddY,
    rotated_addX W h₁ h₂ x x' m z hz]
  linear_combination -m*(W.addX x x' m-x)*hz

private theorem rotatePoint_add (z : K) (hz : z^3=1) (P Q : W.Point) :
    rotatePoint W h₁ h₂ h₃ h₄ z hz (P+Q) =
      rotatePoint W h₁ h₂ h₃ h₄ z hz P + rotatePoint W h₁ h₂ h₃ h₄ z hz Q := by
  rcases P with _ | ⟨x,y,p⟩
  · rfl
  rcases Q with _ | ⟨x',y',q⟩
  · rfl
  · by_cases hv : x=x' ∧ y=W.negY x' y'
    · have h' : y=W.negY (z*x') y' := by simpa [Affine.negY,h₁,h₃] using hv.2
      rw [Affine.Point.add_of_Y_eq hv.1 hv.2]
      change (0 : W.Point) = Affine.Point.some (z*x) y _ + Affine.Point.some (z*x') y' _
      rw [Affine.Point.add_of_Y_eq (congrArg (z*·) hv.1) h']
    · have hv' : ¬(z*x=z*x' ∧ y=W.negY (z*x') y') := by
        rintro ⟨hx,hy⟩
        exact hv ⟨mul_left_cancel₀ (cube_ne_zero hz) hx, by simpa [Affine.negY,h₁,h₃] using hy⟩
      rw [Affine.Point.add_some hv]
      change (Affine.Point.some _ _ _ : W.Point) =
        Affine.Point.some (z*x) y _ + Affine.Point.some (z*x') y' _
      rw [Affine.Point.add_some hv', Affine.Point.some.injEq]
      rw [rotated_slope W h₁ h₂ h₃ h₄ x x' y y' z hz,rotated_addX W h₁ h₂ _ _ _ z hz,
        rotated_addY W h₁ h₂ h₃ _ _ _ _ z hz]
      exact ⟨rfl,rfl⟩

/-- The geometric automorphism (x,y) ↦ (z*x,y), with its verified action on addition. -/
def cubeRotation (z : K) (hz : z^3=1) : W.Point ≃+ W.Point where
  toFun := rotatePoint W h₁ h₂ h₃ h₄ z hz
  invFun := rotatePoint W h₁ h₂ h₃ h₄ z⁻¹ (by rw [inv_pow,hz,inv_one])
  left_inv P := by
    rcases P with _ | ⟨x,y,p⟩
    · rfl
    · simp only [rotatePoint,inv_mul_cancel_left₀ (cube_ne_zero hz)]
  right_inv P := by
    rcases P with _ | ⟨x,y,p⟩
    · rfl
    · simp only [rotatePoint,mul_inv_cancel_left₀ (cube_ne_zero hz)]
  map_add' := rotatePoint_add W h₁ h₂ h₃ h₄ z hz

@[simp] theorem cubeRotation_zero (z : K) (hz : z^3=1) :
    cubeRotation W h₁ h₂ h₃ h₄ z hz 0 = 0 := rfl

theorem cubeRotation_some (z : K) (hz : z^3=1) {x y : K} (p : W.Nonsingular x y) :
    cubeRotation W h₁ h₂ h₃ h₄ z hz (.some x y p) =
    .some (z*x) y (rotatedNonsingular W h₁ h₂ h₃ h₄ p hz) := rfl

end OrbitSeven
