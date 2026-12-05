import KeyaiFormal.OrbitSeven.CubeRotation

/-! A horizontal doubling orbit on y²=x³+b is precisely an eigenline condition. -/
open WeierstrassCurve
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K]
variable (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

/-- Composition multiplies the two coordinate multipliers. -/
theorem cubeRotation_comp_apply (v z : K) (hv : v^3=1) (hz : z^3=1) (P : W.Point) :
    cubeRotation W h₁ h₂ h₃ h₄ v hv (cubeRotation W h₁ h₂ h₃ h₄ z hz P) =
      cubeRotation W h₁ h₂ h₃ h₄ (v*z) (by rw [mul_pow,hv,hz,one_mul]) P := by
  rcases P with _ | ⟨x,y,p⟩
  · rfl
  · rw [cubeRotation_some,cubeRotation_some,cubeRotation_some,Affine.Point.some.injEq]
    exact ⟨(mul_assoc _ _ _).symm,rfl⟩

theorem cubeRotation_square_apply (z : K) (hz : z^3=1) (P : W.Point) :
    cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P) =
      cubeRotation W h₁ h₂ h₃ h₄ (z^2) (by rw [← pow_mul, Nat.mul_comm, pow_mul,hz,one_pow]) P := by
  simpa only [sq] using cubeRotation_comp_apply W h₁ h₂ h₃ h₄ z z hz hz P

theorem cubeRotation_cube_apply (z : K) (hz : z^3=1) (P : W.Point) :
    cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz
      (cubeRotation W h₁ h₂ h₃ h₄ z hz P)) = P := by
  rcases P with _ | ⟨x,y,p⟩
  · rfl
  · rw [cubeRotation_some,cubeRotation_some,cubeRotation_some,Affine.Point.some.injEq]
    exact ⟨by calc z*(z*(z*x)) = z^3*x := by ring
                   _ = x := by rw [hz,one_mul],rfl⟩

/-- Two conjugate cubic multipliers can give the same double only at a point
    fixed by rotation. -/
theorem cubeRotation_disjoint_double {z : K} (hz : z^3=1) (P : W.Point)
    (hP : P ≠ 0) :
    ¬ (cubeRotation W h₁ h₂ h₃ h₄ z hz P = 2 • P ∧
      cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P) = 2 • P) := by
  rintro ⟨h,h'⟩
  let R := cubeRotation W h₁ h₂ h₃ h₄ z hz
  have hfix : R P = P := R.injective (h'.trans h.symm)
  change R P = 2 • P at h
  have he : P = P+P := hfix.symm.trans (h.trans (two_nsmul _))
  exact hP (add_left_cancel (he.symm.trans (add_zero P).symm))

/-- On a j-zero short model, doubling preserves the ordinate on the triple exactly
    when one nontrivial cubic rotation sends its initial point to its double. -/
theorem horizontal_iff_cubeRotation_double {x₀ x₁ x₂ y₀ y₁ y₂ : K} (hx : x₀ ≠ x₁)
    (p : W.Nonsingular x₀ y₀) (q : W.Nonsingular x₁ y₁) (r : W.Nonsingular x₂ y₂)
    (hd₀ : Affine.Point.some x₀ y₀ p + .some x₀ y₀ p = .some x₁ y₁ q)
    (hd₁ : Affine.Point.some x₁ y₁ q + .some x₁ y₁ q = .some x₂ y₂ r) :
    (y₁ = y₀ ∧ y₂ = y₀) ↔ ∃ (z : K) (_ : z ≠ 1) (hz : z^3=1),
      cubeRotation W h₁ h₂ h₃ h₄ z hz (.some x₀ y₀ p) = 2 • Affine.Point.some x₀ y₀ p := by
  constructor
  · rintro ⟨h₀,h₂'⟩
    subst y₁
    subst y₂
    have ep : y₀^2=x₀^3+W.a₆ := by
      simpa [h₁,h₂,h₃,h₄] using (W.equation_iff x₀ y₀).mp p.1
    have eq : y₀^2=x₁^3+W.a₆ := by
      simpa [h₁,h₂,h₃,h₄] using (W.equation_iff x₁ y₀).mp q.1
    have cube : x₀^3=x₁^3 := add_right_cancel (ep.symm.trans eq)
    have hx₀ : x₀≠0 := by
      rintro rfl
      have hx₁ : x₁=0 := by simpa using cube.symm
      exact hx hx₁.symm
    have hz : (x₁/x₀)^3=1 := by rw [div_pow,← cube,div_self (pow_ne_zero _ hx₀)]
    refine ⟨x₁/x₀, fun e => hx ((div_eq_one_iff_eq hx₀).mp e).symm,hz,?_⟩
    rw [two_nsmul,hd₀,cubeRotation_some,Affine.Point.some.injEq]
    exact ⟨div_mul_cancel₀ _ hx₀,rfl⟩
  · rintro ⟨z,_,hz,he⟩
    let R := cubeRotation W h₁ h₂ h₃ h₄ z hz
    have h₀ : R (.some x₀ y₀ p) = .some x₁ y₁ q := by simpa only [two_nsmul,hd₀] using he
    have h₁' : R (.some x₁ y₁ q) = .some x₂ y₂ r := by
      calc
        R (.some x₁ y₁ q) = R (Affine.Point.some x₀ y₀ p + .some x₀ y₀ p) := congrArg R hd₀.symm
        _ = .some x₁ y₁ q + .some x₁ y₁ q := by rw [map_add,h₀]
        _ = _ := hd₁
    dsimp only [R] at h₀ h₁'
    rw [cubeRotation_some,Affine.Point.some.injEq] at h₀ h₁'
    exact ⟨h₀.2.symm,h₁'.2.symm.trans h₀.2.symm⟩

end OrbitSeven
