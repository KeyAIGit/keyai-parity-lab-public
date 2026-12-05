import KeyaiFormal.OrbitSeven.RotationCriterion
import KeyaiFormal.OrbitSeven.OrderSevenMinimum

/-! On the short model with vanishing linear coefficient, a fixed primitive
cubic rotation distinguishes the two possible separation thresholds. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)

omit [DecidableEq K] in
/-- A nonidentity cubic root belongs to the conjugate pair of any given primitive root. -/
theorem nontrivial_cube_root_dichotomy {z u : K} (hz : z^3=1) (hz1 : z≠1)
    (hu : u^3=1) (hu1 : u≠1) : u=z ∨ u=z^2 := by
  have quad (v : K) (hv : v^3=1) (hv1 : v≠1) : v^2+v+1=0 := by
    have h : (v-1)*(v^2+v+1)=0 := by linear_combination hv
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hv1)
  have h : (u-z)*(u-z^2)=0 := by
    linear_combination quad u hu hu1 - u * quad z hz hz1 + hz
  simpa only [mul_eq_zero,sub_eq_zero] using h

/-- For any marked point of order seven, the first ordinate test alone identifies
one of the two cubic rotations. Smoothness and the marked order are explicit. -/
theorem ordinate_double_iff_rotation_or_square (z : K) (hz : z^3=1) (hz1 : z≠1)
    (P : W.Point) (hp : addOrderOf P=7) :
    ordinate W P = ordinate W (2 • P) ↔
      cubeRotation W h₁ h₂ h₃ h₄ z hz P = 2 • P ∨
      cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P) = 2 • P := by
  obtain ⟨g⟩ := exists_sevenTriple W h₁ h₃ P hp
  have d₀ : Point.some _ _ g.p₀ + .some _ _ g.p₀ = .some _ _ g.p₁ := by
    rw [← g.eq₀,← g.eq₁,two_nsmul]
  have d₁ : Point.some _ _ g.p₁ + .some _ _ g.p₁ = .some _ _ g.p₂ := by
    rw [← g.eq₁,← g.eq₂,← add_nsmul]
  have hor := horizontal_iff_cubeRotation_double W h₁ h₂ h₃ h₄ g.d₀₁ g.p₀ g.p₁ g.p₂ d₀ d₁
  rw [← g.eq₀] at hor
  constructor
  · intro h
    rw [congrArg (ordinate W) g.eq₀,congrArg (ordinate W) g.eq₁] at h
    have hxy := Option.some.inj h
    have hs : g.s=0 := by
      by_contra hn
      exact g.d₀₁ (mul_left_cancel₀ hn (add_right_cancel hxy))
    obtain ⟨u,hu1,hu,he⟩ := hor.mp (by simp [hs])
    rcases nontrivial_cube_root_dichotomy hz hz1 hu hu1 with rfl | rfl
    · exact Or.inl he
    · exact Or.inr ((cubeRotation_square_apply W h₁ h₂ h₃ h₄ z hz P).trans he)
  · intro h
    have H : ∃ (u : K) (_ : u≠1) (hu : u^3=1), cubeRotation W h₁ h₂ h₃ h₄ u hu P = 2 • P := by
      rcases h with h | h
      · exact ⟨z,hz1,hz,h⟩
      · have hz' : z^2≠1 := by
          intro e
          exact hz1 (by simpa only [pow_succ z 2,e,one_mul] using hz)
        refine ⟨z^2,hz',by rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow],?_⟩
        exact (cubeRotation_square_apply W h₁ h₂ h₃ h₄ z hz P).symm.trans h
    rw [congrArg (ordinate W) g.eq₀,congrArg (ordinate W) g.eq₁]
    exact congrArg some (hor.mpr H).1.symm

/-- For the two-orbit sign assignment, the least pole bound is three exactly
on the two rotation eigenlines, and seven at every other marked point of order seven. -/
theorem cm_order_seven_separator [CharZero K] (z : K) (hz : z^3=1) (hz1 : z≠1)
    (P : W.Point) (hp : addOrderOf P=7) (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔
      (if cubeRotation W h₁ h₂ h₃ h₄ z hz P = 2 • P ∨
         cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P) = 2 • P
       then 3 else 7) ≤ d := by
  rw [order_seven_minimum W h₁ h₂ h₃ P hp]
  have hh := ordinate_double_iff_rotation_or_square W h₁ h₂ h₃ h₄ z hz hz1 P hp
  by_cases h : ordinate W P = ordinate W (2 • P)
  · rw [if_pos h,if_pos (hh.mp h)]
  · rw [if_neg h,if_neg (fun e => h (hh.mpr e))]

end OrbitSeven
