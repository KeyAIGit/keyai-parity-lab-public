import KeyaiFormal.OrbitSeven.CanonicalOrdinateMembership
import KeyaiFormal.OrbitSeven.PartitionDiscrepancy
import KeyaiFormal.OrbitSeven.LargeSetScopeExample
import KeyaiFormal.OrbitSeven.IntervalParameterBounds

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u

/-- Sharp one-sided ordinate factor for the nonzero canonical marks, with
one independent answer allowed at the identity. -/
def LargeSetOrdinateBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K),
    W.a₁=0 → W.a₂=0 → W.a₃=0 →
    ∀ (G : W.Point) (m : ℕ), 0<m → addOrderOf G=2*m+1 →
    ∀ (S : Finset K) (decode : Bool → Bool) (origin : Bool),
    let observed (P : W.Point) := decide (ordinate W P ∈ S.image some)
    let total := PairObservation.pairHits (fun i : Fin m => observed (PuncturedParity.evenPoint G i))
      (fun i : Fin m => observed (PuncturedParity.oddPoint G i.rev)) decode
    total ≤ m+3*(OrdinateReflection.boundary S).card ∧
    total+(if origin=false then 1 else 0) ≤ m+1+3*(OrdinateReflection.boundary S).card

/-- A uniform per-cell discrepancy controls any Boolean partition of the cells. -/
def LargeSetCellBound : Prop :=
  ∀ {C : Type u} [Fintype C] [DecidableEq C] {m : ℕ} (e o : Fin m → C)
    (d : C → Bool) (Δ : ℤ), (∀ c, |PartitionDiscrepancy.disparity e o c| ≤ Δ) →
    (PairObservation.pairHits e o d : ℤ) ≤ m +
      (min (Finset.univ.filter (fun c => d c=false)).card
        (Finset.univ.filter (fun c => d c=true)).card : ℕ)*Δ

section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The additional endpoint of {-1,0,1,2} attains three reflected pairs
on the specified smooth model over the field with seven elements. -/
def LargeSetEndpointSharpness : Prop :=
  let W := OrdinateReflection.Seven.curve
  ∃ T : Finset W.Point, (∀ P∈T,-P∈T) ∧
    (T.filter (fun P => ordinate W P ∈ (({-1,0,1,2} : Finset (ZMod 7)).image some) ∧
      ordinate W (-P) ∉ (({-1,0,1,2} : Finset (ZMod 7)).image some))).card=3
end

/-- The same observable on the same four rational marks gives optimal scores
four and two for two different membership sets. -/
def LargeSetToyExample : Prop :=
  LargeSetScopeExample.agreements Polynomial.X LargeSetScopeExample.positive id=4 ∧
  (∀ d : Bool → Bool, LargeSetScopeExample.agreements Polynomial.X LargeSetScopeExample.positive d≤4) ∧
  (∀ d : Bool → Bool, LargeSetScopeExample.agreements Polynomial.X LargeSetScopeExample.central d=2)

/-- Bounds for two explicit real constants evaluated at the stated
coordinate modulus and subgroup order. -/
def LargeSetIntervalParameterBounds : Prop :=
  let p := IntervalParameters.p
  let n := StandardOrder.n
  4*Real.sqrt p*(1+Real.log p)*(2+Real.log n) / ((n:ℝ)-1) < 1/(2:ℝ)^111 ∧
    4*Real.sqrt p*(2+Real.log p)^2*(2+Real.log n) / ((n:ℝ)-1) < 1/(2:ℝ)^103

end OrbitSeven
