import KeyaiFormal.OrbitSeven.OrderSevenMinimum
import KeyaiFormal.OrbitSeven.HorizontalCM

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

include h₁ h₂ h₃ in
/-- A marked point of order seven with the same ordinate after doubling
    forces the linear coefficient in the short cubic to vanish. -/
theorem horizontal_seven_a4 (P : W.Point) (hp : addOrderOf P=7)
    (hord : ordinate W P = ordinate W (2 • P)) : W.a₄=0 := by
  obtain ⟨g⟩ := exists_sevenTriple W h₁ h₃ P hp
  rw [congrArg (ordinate W) g.eq₀, congrArg (ordinate W) g.eq₁] at hord
  have hline : g.s*g.x₀+g.t = g.s*g.x₁+g.t := Option.some.inj hord
  have hs : g.s = 0 := by
    by_contra h
    exact g.d₀₁ (mul_left_cancel₀ h (add_right_cancel hline))
  have p : W.Nonsingular g.x₀ g.t := by simpa [hs] using g.p₀
  have q : W.Nonsingular g.x₁ g.t := by simpa [hs] using g.p₁
  have r : W.Nonsingular g.x₂ g.t := by simpa [hs] using g.p₂
  have e₀ : P = .some _ _ p := by simpa [hs] using g.eq₀
  have e₁ : 2 • P = .some _ _ q := by simpa [hs] using g.eq₁
  have e₂ : 4 • P = .some _ _ r := by simpa [hs] using g.eq₂
  apply horizontal_doublings_a4 W h₁ h₂ h₃ g.d₀₁ g.d₀₂ g.d₁₂ p q r
  · rw [← e₀, ← e₁, two_nsmul]
  · rw [← e₁, ← e₂, ← add_nsmul]

/-- Uniform result for all marked subgroups on all short smooth models with nonzero j. -/
theorem nonzero_j_exact_seven [W.IsElliptic] (hj : W.j ≠ 0) (P : W.Point)
    (hp : addOrderOf P = 7) (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔ 7 ≤ d := by
  rw [order_seven_minimum W h₁ h₂ h₃ P hp, if_neg]
  intro h
  letI : W.IsShortNF := ⟨h₁,h₂,h₃⟩
  exact hj (W.j_eq_zero (by rw [W.c₄_of_isShortNF,horizontal_seven_a4 W h₁ h₂ h₃ P hp h,mul_zero]))

end OrbitSeven
