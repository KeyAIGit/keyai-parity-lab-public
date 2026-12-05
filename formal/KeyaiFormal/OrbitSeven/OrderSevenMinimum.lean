import KeyaiFormal.OrbitSeven.OrbitLabels
import KeyaiFormal.OrbitSeven.TorsionTriple
import KeyaiFormal.OrbitSeven.HorizontalThree
import KeyaiFormal.OrbitSeven.ExactSeven

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- For an actual point of order seven the pole bound is sharp in both cases.
    Equality of the first two ordinates is a condition on the marked group point. -/
theorem order_seven_minimum (P : W.Point) (hp : addOrderOf P = 7) (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔
      (if ordinate W P = ordinate W (2 • P) then 3 else 7) ≤ d := by
  obtain ⟨g⟩ := exists_sevenTriple W h₁ h₃ P hp
  rw [orbitSeparator_in_coordinates W h₁ h₂ h₃ g.p₀ g.p₁ g.p₂ g.eq₀ g.eq₁ g.eq₂,
    congrArg (ordinate W) g.eq₀, congrArg (ordinate W) g.eq₁]
  change SeparatorExists W h₁ h₂ h₃ _ _ _ d ↔
    (if some (g.s*g.x₀+g.t) = some (g.s*g.x₁+g.t) then 3 else 7) ≤ d
  by_cases hz : g.s = 0
  · have hh := separator_exact_three W h₁ h₂ h₃
      (x₀ := g.x₀) (x₁ := g.x₁) (x₂ := g.x₂)
      (t := g.t) (by simpa [hz] using g.p₀.1)
      (by simpa [hz] using g.p₁.1) (by simpa [hz] using g.p₂.1) d
    have ht : g.t ≠ 0 := by simpa [hz] using g.n₀
    simpa [hz,ht] using hh
  · have hs : g.s*g.x₀+g.t ≠ g.s*g.x₁+g.t := by
      intro h
      exact g.d₀₁ (mul_left_cancel₀ hz (add_right_cancel h))
    simp only [Option.some.injEq, if_neg hs]
    apply (separator_exact_seven W h₁ h₂ h₃ hz g.d₀₁ g.d₀₂ g.d₁₂ g.p₀.1 g.p₁.1 g.p₂.1 d).trans
    exact ⟨fun h => h.2.2.2, fun hd => ⟨g.n₀,g.n₁,g.n₂,hd⟩⟩

end OrbitSeven
