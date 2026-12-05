import KeyaiFormal.OrbitSeven.OrbitDivisors
import KeyaiFormal.OrbitSeven.FreePoleSeparator

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
universe u v

def CubicFibreObstruction : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [Infinite K]
    {m : ℕ} (a : Fin m → W.Point), Function.Injective a → (∀ i, a i ≠ 0) →
    ∀ (F : W.FunctionField) (r : K), (∀ i, HasFiniteValue W F r (a i)) →
    F ≠ algebraMap K _ r → (m : Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField

def BalancedMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K),
    W.a₁=0 → W.a₂=0 → W.a₃=0 → ∀ {ι : Type v} [Fintype ι] [Nonempty ι]
    (a b : ι → W.Point), Function.Injective a → Function.Injective b →
    (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → Disjoint (Set.range a) (Set.range b) →
    ∑ i, a i=0 → ∑ i, b i=0 → ∀ d : ℕ,
    (∃ F : W.FunctionField, ((∀ i, HasFiniteValue W F 1 (a i)) ∧
         (∀ i, HasFiniteValue W F (-1) (b i))) ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d : Cardinal)) ↔ Fintype.card ι ≤ d

def CosetPoleLength : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), ∀ {q : ℕ} [Fact q.Prime], 5 ≤ q →
    ∀ H : Subgroup (ZMod q)ˣ, H.index=2 → ∀ c e : (ZMod q)ˣ, c⁻¹*e ∉ H →
    ∀ P : W.Point, addOrderOf P=q → ∀ d : ℕ,
      (∃ (F : W.FunctionField) (k : ℕ),
        ((∀ Q ∈ Set.range (cosetPoint H c P), HasFiniteValue W F 1 Q) ∧
         (∀ Q ∈ Set.range (cosetPoint H e P), HasFiniteValue W F (-1) Q)) ∧
         RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔ (q-1)/2 ≤ d

end OrbitSeven
