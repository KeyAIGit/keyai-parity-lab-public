import KeyaiFormal.OrbitSeven.OrbitLabels

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

/-- An order-seven subgroup has the specified pole minimum for some generator. -/
def linesAtMinimum (m : ℕ) : Set (AddSubgroup W.Point) :=
  {H | ∃ P : W.Point, addOrderOf P = 7 ∧ H = AddSubgroup.zmultiples P ∧
    ∀ d : ℕ, OrbitSeparator W h₁ h₂ h₃ P d ↔ m ≤ d}

end OrbitSeven
