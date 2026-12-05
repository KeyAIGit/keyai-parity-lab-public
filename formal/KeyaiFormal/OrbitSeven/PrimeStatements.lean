import KeyaiFormal.OrbitSeven.OrbitDivisors
import KeyaiFormal.OrbitSeven.FreePoleSeparator

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u

/-- The statement uses the actual canonical multiples in each coset and the
    extension degree of the map. No restrictions on the position of the poles. -/
def PrimeCosetMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K),
    W.a₁=0 → W.a₂=0 → W.a₃=0 → ∀ {q : ℕ} [Fact q.Prime], 5 ≤ q →
    ∀ H : Subgroup (ZMod q)ˣ, H.index=2 → ∀ c e : (ZMod q)ˣ, c⁻¹*e ∉ H →
    ∀ P : W.Point, addOrderOf P=q → ∀ d : ℕ,
      (∃ F : W.FunctionField,
        ((∀ Q ∈ Set.range (cosetPoint H c P), FreePole.HasFiniteValue W F 1 Q) ∧
         (∀ Q ∈ Set.range (cosetPoint H e P), FreePole.HasFiniteValue W F (-1) Q)) ∧
        Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d : Cardinal)) ↔
      (q-1)/2 ≤ d

end OrbitSeven
