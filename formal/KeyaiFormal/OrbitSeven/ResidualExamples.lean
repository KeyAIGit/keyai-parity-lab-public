import KeyaiFormal.OrbitSeven.RationalThreeExample
import KeyaiFormal.OrbitSeven.MobiusResidue
import KeyaiFormal.OrbitSeven.SplitFibreDegree

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
universe u v

open RationalThreeExample in
def RationalTripleSeparator : Prop :=
  HasFiniteValue W separator 1 P ∧ HasFiniteValue W separator (-1) Q ∧
  RegularAtInfinityWithPoleLength W rfl rfl rfl separator 2 ∧
  Module.rank (IntermediateField.adjoin ℚ {separator}) W.FunctionField = 2

theorem rational_triple_separator_checked : RationalTripleSeparator :=
  ⟨RationalThreeExample.values.1, RationalThreeExample.values.2,
   RationalThreeExample.regular_and_length_two, RationalThreeExample.degree_two⟩

def SplitPolarDegree : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic],
    W.a₁=0 → W.a₂=0 → W.a₃=0 → ∀ F : W.FunctionField, Transcendental K F →
    ∀ {ι : Type v} [Fintype ι] (b : ι → W.Point), Function.Injective b →
    (∀ i,b i≠0) → ∀ w : ι → ℕ, denominatorIdeal W F = ∏ i,(pointIntegralIdeal W (b i))^(w i) →
    Module.rank (IntermediateField.adjoin K {F}) W.FunctionField =
      ((max (PrescribedDivisors.polarLength W F) (PrescribedDivisors.polarLength W F⁻¹) : ℕ) : Cardinal)

end OrbitSeven
