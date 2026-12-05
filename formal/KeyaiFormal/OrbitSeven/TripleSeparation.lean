import KeyaiFormal.OrbitSeven.OddProjection

/-! Pole bounds for separation on three specified pairs of opposite affine points. -/

open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven

/-- Increasing the exponent preserves extension to the local ring. -/
theorem PoleTest.PoleAtMost.mono {R : Type*} [CommRing R] {t : R} {d D : ℕ}
    {f : Localization.Away t} (hf : PoleTest.PoleAtMost t d f) (hle : d ≤ D) :
    PoleTest.PoleAtMost t D f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨g, hg⟩ := hf
  refine ⟨t^k * g, ?_⟩
  rw [map_mul, map_pow, hg, pow_add]
  ac_rfl

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

theorem hasPoleAtMost_mono {f : W.CoordinateRing} {d D : ℕ}
    (hf : HasPoleAtMost W h₁ h₂ h₃ f d) (hle : d ≤ D) :
    HasPoleAtMost W h₁ h₂ h₃ f D :=
  PoleTest.PoleAtMost.mono hf hle

/-- Existence of an affine-regular function with a pole of order at most d at infinity,
    equal to +1 on the three given points and −1 on their negatives. -/
def SeparatorExists {x₀ y₀ x₁ y₁ x₂ y₂ : K}
    (p₀ : W.Equation x₀ y₀) (p₁ : W.Equation x₁ y₁) (p₂ : W.Equation x₂ y₂) (d : ℕ) : Prop :=
  ∃ f : W.CoordinateRing, HasPoleAtMost W h₁ h₂ h₃ f d ∧
    evalPoint W p₀ f = 1 ∧ evalPoint W p₁ f = 1 ∧ evalPoint W p₂ f = 1 ∧
    evalPoint W (oppositeEquation W h₁ h₃ p₀) f = -1 ∧
    evalPoint W (oppositeEquation W h₁ h₃ p₁) f = -1 ∧
    evalPoint W (oppositeEquation W h₁ h₃ p₂) f = -1

theorem separatorExists_mono {x₀ y₀ x₁ y₁ x₂ y₂ : K}
    (p₀ : W.Equation x₀ y₀) (p₁ : W.Equation x₁ y₁) (p₂ : W.Equation x₂ y₂)
    {d D : ℕ} (hsep : SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ d) (hle : d ≤ D) :
    SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ D := by
  obtain ⟨f, hf, hvals⟩ := hsep
  exact ⟨f, hasPoleAtMost_mono W h₁ h₂ h₃ hf hle, hvals⟩

/-- A separator on a nonhorizontal line needs a pole of order at least seven. -/
theorem seven_le_of_separator [CharZero K] {s t x₀ x₁ x₂ : K} {d : ℕ}
    (hs : s ≠ 0) (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
    (p₂ : W.Equation x₂ (s*x₂+t)) (hsep : SeparatorExists W h₁ h₂ h₃ p₀ p₁ p₂ d) :
    7 ≤ d := by
  by_contra hlt
  have hle : d ≤ 6 := by omega
  obtain ⟨f, hd, v₀, v₁, v₂, n₀, n₁, n₂⟩ := separatorExists_mono W h₁ h₂ h₃ p₀ p₁ p₂ hsep hle
  exact hs (separator_line_horizontal W h₁ h₂ h₃ f hd d₀₁ d₀₂ d₁₂ p₀ p₁ p₂
    v₀ v₁ v₂ n₀ n₁ n₂)

end OrbitSeven
