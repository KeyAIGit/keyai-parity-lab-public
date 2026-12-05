import KeyaiFormal.OrbitSeven.TripleSeparation

/-! The horizontal case of the pole-order problem, including the obstruction at y=0. -/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

/-- Any function that distinguishes even one point from its negative
needs pole order at least three at infinity. -/
theorem three_le_of_opposite_pair [CharZero K] {x y : K} (P : W.Equation x y)
    {d : ℕ} (f : W.CoordinateRing) (hd : HasPoleAtMost W h₁ h₂ h₃ f d)
    (hpair : evalPoint W P f ≠ evalPoint W (oppositeEquation W h₁ h₃ P) f) : 3 ≤ d := by
  let H := oddPart W h₁ h₃ f
  have hval : evalPoint W P H ≠ 0 := by
    rw [show H = oddPart W h₁ h₃ f from rfl, evalPoint_oddPart]
    exact mul_ne_zero (inv_ne_zero (by norm_num)) (sub_ne_zero.mpr hpair)
  obtain ⟨q,hq⟩ := (odd_iff_pure_ordinate W h₁ h₃ H).mp (oddPart_is_odd W h₁ h₃ f)
  have hnonzero : q ≠ 0 := by
    rintro rfl
    exact hval (by rw [hq, zero_smul, map_zero])
  have hbound : HasPoleAtMost W h₁ h₂ h₃ H d := oddPart_pole_bound W h₁ h₂ h₃ f d hd
  rw [hq] at hbound
  have := (poleBound_pure_iff W h₁ h₂ h₃ hnonzero d).mp hbound
  omega

private theorem eval_const_ordinate {x y : K} (P : W.Equation x y) (c : K) :
    evalPoint W P (C c • CoordinateRing.mk W Y) = c*y := by
  rw [CoordinateRing.smul, map_mul, evalPoint, AdjoinRoot.evalEval_mk, AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

/-- For three points of common ordinate, separation is possible exactly for
a nonzero ordinate and a pole bound of at least three. Repeated points are allowed. -/
theorem separator_exact_three [CharZero K] {x₀ x₁ x₂ t : K}
    (p₀ : W.Equation x₀ t) (p₁ : W.Equation x₁ t) (p₂ : W.Equation x₂ t) (d : ℕ) :
    SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ d ↔ t ≠ 0 ∧ 3 ≤ d := by
  constructor
  · rintro ⟨f, hf, v₀, _, _, n₀, _, _⟩
    have hn : evalPoint W p₀ f ≠ evalPoint W (oppositeEquation W h₁ h₃ p₀) f := by
      rw [v₀,n₀]
      norm_num
    refine ⟨?_, three_le_of_opposite_pair W h₁ h₂ h₃ p₀ f hf hn⟩
    rintro rfl
    exact hn (by simp only [neg_zero])
  · rintro ⟨ht,hd⟩
    have hq : C t⁻¹ ≠ 0 := C_ne_zero.mpr (inv_ne_zero ht)
    refine ⟨C t⁻¹ • CoordinateRing.mk W Y,
      (poleBound_pure_iff W h₁ h₂ h₃ hq d).mpr (by simpa using hd), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [eval_const_ordinate]
    all_goals simp [ht]

end OrbitSeven
