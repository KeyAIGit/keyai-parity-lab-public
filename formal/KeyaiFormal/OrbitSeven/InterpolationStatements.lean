import KeyaiFormal.OrbitSeven.PairedInterpolation
import KeyaiFormal.OrbitSeven.FreePoleSeparator

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u v

def PairedMinimum : Prop :=
  ∀ {K : Type u} {ι : Type v} [Field K] [DecidableEq ι] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [DecidableEq K] [CharZero K]
    (s : Finset ι) (x y a : ι → K) (p : ∀ i, W.Equation (x i) (y i)),
    Set.InjOn x s → (∀ i ∈ s, y i ≠ 0) → ∀ d : ℕ,
    PairedSeparator W h₁ h₂ h₃ s p a d ↔
      interpolationPole (Lagrange.interpolate s x (fun i => a i / y i)) ≤ d

def NormPoleFiltration : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (f : W.CoordinateRing) (d : ℕ),
    HasPoleAtMost W h₁ h₂ h₃ f d ↔ (Algebra.norm K[X] f).degree ≤ (d : WithBot ℕ)

def FreeMinimum : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
    (_ : W.a₁=0) (_ : W.a₂=0) (_ : W.a₃=0) (P : W.Point), addOrderOf P=7 → ∀ d : ℕ,
    (∃ F : W.FunctionField, (∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
      FreePole.HasFiniteValue W F 1 Q ∧ FreePole.HasFiniteValue W F (-1) (-Q)) ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d : Cardinal)) ↔ 3 ≤ d

end OrbitSeven
