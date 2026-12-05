import KeyaiFormal.OrbitSeven.TripleSeparation
import KeyaiFormal.OrbitSeven.QuadraticSeparator

open WeierstrassCurve
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

/-- At a point with ordinate zero reflection fixes the point, so opposite labels conflict. -/
private theorem ordinate_ne_zero [CharZero K] {x y : K} (p : W.Equation x y)
    (f : W.CoordinateRing) (hp : evalPoint W p f = 1)
    (hn : evalPoint W (oppositeEquation W h₁ h₃ p) f = -1) : y ≠ 0 := by
  rintro rfl
  have eqEval : evalPoint W (oppositeEquation W h₁ h₃ p) f = evalPoint W p f := by
    simp only [neg_zero]
  rw [eqEval, hp] at hn
  norm_num at hn

/-- Exact feasibility for a nonhorizontal triple with distinct abscissas.
    The conditions on the ordinates are part of the equivalence. -/
theorem separator_exact_seven [CharZero K] {s t x₀ x₁ x₂ : K} (hs : s ≠ 0)
    (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
    (p₂ : W.Equation x₂ (s*x₂+t)) (d : ℕ) :
    SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ d ↔
      s*x₀+t ≠ 0 ∧ s*x₁+t ≠ 0 ∧ s*x₂+t ≠ 0 ∧ 7 ≤ d := by
  constructor
  · intro hex
    have hmin := seven_le_of_separator W h₁ h₂ h₃ hs d₀₁ d₀₂ d₁₂ p₀ p₁ p₂ hex
    obtain ⟨f, _, v₀, v₁, v₂, n₀, n₁, n₂⟩ := hex
    exact ⟨ordinate_ne_zero W h₁ h₃ p₀ f v₀ n₀, ordinate_ne_zero W h₁ h₃ p₁ f v₁ n₁,
      ordinate_ne_zero W h₁ h₃ p₂ f v₂ n₂, hmin⟩
  · rintro ⟨n₀,n₁,n₂,hle⟩
    have hseven := exists_quadratic_separator W h₁ h₂ h₃ p₀ p₁ p₂ d₀₁ d₀₂ d₁₂ n₀ n₁ n₂
    exact separatorExists_mono W h₁ h₂ h₃ p₀ p₁ p₂ hseven hle

end OrbitSeven
