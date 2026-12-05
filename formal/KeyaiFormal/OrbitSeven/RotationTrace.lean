import KeyaiFormal.OrbitSeven.RotationCriterion

/-! A primitive cubic rotation satisfies the Eisenstein relation on the entire
point group, including its fixed points and the points of order two. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)

/-- The chord through P and its rotation (the tangent when they coincide)
is horizontal. Its third intersection is the twice-rotated point. -/
theorem cubeRotation_trace [CharZero K] (z : K) (hz : z^3=1) (hz1 : z≠1) (P : W.Point) :
    P + cubeRotation W h₁ h₂ h₃ h₄ z hz P +
      cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P) = 0 := by
  have quad : z^2+z+1=0 := (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination hz)).resolve_left (sub_ne_zero.mpr hz1)
  rcases P with _ | ⟨x,y,p⟩
  · rfl
  · rw [cubeRotation_some,cubeRotation_some]
    have fixed_x (hx : x=z*x) : x=0 := by
      exact (mul_eq_zero.mp (show (z-1)*x=0 by linear_combination -hx)).resolve_left (sub_ne_zero.mpr hz1)
    have nv : ¬ (x=z*x ∧ y=W.negY (z*x) y) := by
      rintro ⟨hx,hy⟩
      have h₀ := fixed_x hx
      have hY : y= -y := by simpa [negY,h₁,h₃] using hy
      have h₀' : y=0 := by linear_combination hY/2
      have hsing := (W.nonsingular_iff' x y).mp p
      simp [h₀,h₀',h₁,h₂,h₃,h₄] at hsing
    have hs : W.slope x (z*x) y y=0 := by
      by_cases hx : x=z*x
      · rw [slope_of_Y_ne hx (fun hy => nv ⟨hx,hy⟩)]
        simp [fixed_x hx,h₁,h₂,h₃,h₄]
      · rw [slope_of_X_ne hx,sub_self,zero_div]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [Point.add_some nv,Point.neg_some,Point.some.injEq]
    simp only [hs,addX,addY,negAddY,negY,h₁,h₂,h₃,zero_mul,zero_pow (by decide : 2≠0),
      zero_add,add_zero,sub_zero]
    constructor
    · linear_combination -x*quad
    · trivial

end OrbitSeven
