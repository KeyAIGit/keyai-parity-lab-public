import KeyaiFormal.OrbitSeven.RationalIndependence
import KeyaiFormal.OrbitSeven.FreePoleLower

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- Distinct abscissas in one fibre give a lower bound in the actual function-field
    degree. The cardinal rank statement also covers infinitely generated extensions. -/
theorem three_le_rank (h₁ : W.a₁=0) (h₃ : W.a₃=0) (P : W.Point) (hp : addOrderOf P=7)
    (F : W.FunctionField)
    (vals : ∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
      HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q)) :
    3 ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField := by
  obtain ⟨T⟩ := exists_sevenTriple W h₁ h₃ P hp
  have hi := independent_over_simple F (affineX W) (no_quadratic_relation W F T vals)
  simpa using hi.cardinal_lift_le_rank

end OrbitSeven.FreePole
