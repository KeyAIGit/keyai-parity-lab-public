import KeyaiFormal.OrbitSeven.TripleSeparation

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)

/-- The ordinate is defined only on the affine chart. -/
def ordinate : W.Point → Option K
  | .zero => none
  | .some _ y _ => some y

/-- The function takes the specified value at this affine point. -/
def HasValue (f : W.CoordinateRing) (v : K) : W.Point → Prop
  | .zero => False
  | .some _ _ h => evalPoint W h.1 f = v

variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Existence on the two specified triples, stated on group points without
    choosing a line, affine coordinates, or representatives for the triples. -/
def OrbitSeparator [DecidableEq K] (P : W.Point) (d : ℕ) : Prop :=
  ∃ f : W.CoordinateRing, HasPoleAtMost W h₁ h₂ h₃ f d ∧
    HasValue W f 1 P ∧ HasValue W f 1 (2 • P) ∧ HasValue W f 1 (4 • P) ∧
    HasValue W f (-1) (-P) ∧ HasValue W f (-1) (-(2 • P)) ∧ HasValue W f (-1) (-(4 • P))

private theorem hasValue_negative {x y : K} (p : W.Nonsingular x y)
    (f : W.CoordinateRing) (v : K) :
    HasValue W f v (-(Point.some x y p)) ↔
      evalPoint W (oppositeEquation W h₁ h₃ p.1) f = v := by
  rw [Point.neg_some]
  change evalPoint W _ f = v ↔ _
  simp only [negY, h₁, h₃, zero_mul, sub_zero]

theorem orbitSeparator_in_coordinates [DecidableEq K] {P : W.Point}
    {x₀ y₀ x₁ y₁ x₂ y₂ : K}
    (p₀ : W.Nonsingular x₀ y₀) (p₁ : W.Nonsingular x₁ y₁) (p₂ : W.Nonsingular x₂ y₂)
    (e₀ : P = .some _ _ p₀) (e₁ : 2 • P = .some _ _ p₁) (e₂ : 4 • P = .some _ _ p₂)
    (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔ SeparatorExists W h₁ h₂ h₃ p₀.1 p₁.1 p₂.1 d := by
  unfold OrbitSeparator SeparatorExists
  rw [e₁, e₂, e₀]
  simp only [hasValue_negative W h₁ h₃]
  rfl

end OrbitSeven
