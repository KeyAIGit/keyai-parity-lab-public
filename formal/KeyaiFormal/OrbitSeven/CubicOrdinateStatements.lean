import KeyaiFormal.OrbitSeven.CubeRotation
import KeyaiFormal.OrbitSeven.OrbitLabels
import KeyaiFormal.OrbitSeven.CubicOrbitAgreement
import KeyaiFormal.OrbitSeven.StandardOrderConsequences

/-! Standalone proposition types for verifying the cubic-ordinate agreement
results. In each statement the coefficients, order and group action are
explicit. The scalar group and curve coordinate field may differ. -/

open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven
universe u

def StableCubicOrdinateScalar : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0),
    (2:K)≠0 → ∀ (z:K) (hz:z^3=1), z≠1 →
    ∀ (G:W.Point) {n:ℕ} [NeZero n], addOrderOf G=n →
    cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G →
    ∃ lam : ZMod n, cubeRotation W h₁ h₂ h₃ h₄ z hz G=lam.val • G ∧
      lam^2+lam+1=0 ∧ ∀ k : ZMod n, ordinate W ((lam*k).val • G)=ordinate W (k.val • G)

def CubicOrdinateProbability : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0),
    (2:K)≠0 → ∀ (z:K) (hz:z^3=1), z≠1 →
    ∀ (G:W.Point) {n:ℕ} [Fact n.Prime], n≠2 → addOrderOf G=n →
    cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G →
    ∀ (dec : Option K → Bool) (B : ℕ), 1≤B → 3*(2*B+1)^2<n →
    let h := CubicOrbitAgreement.hits (fun k : ZMod n => dec (ordinate W (k.val • G)))
    let η := Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2/(B:ℝ))
    ((h:ℝ)/(n-1 : ℝ) ≤ 3/4+((n:ℝ)*η-1)/(4*(n-1:ℝ))) ∧
      (((h:ℝ)+1)/n ≤ 3/4+η/4)

def StandardCubicOrdinateProbability : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0),
    (2:K)≠0 → ∀ (z:K) (hz:z^3=1), z≠1 →
    ∀ (G:W.Point) [Fact StandardOrder.n.Prime], addOrderOf G=StandardOrder.n →
    cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G →
    ∀ (dec : Option K → Bool),
    let h := CubicOrbitAgreement.hits
      (fun k : ZMod StandardOrder.n => dec (ordinate W (k.val • G)))
    ((h:ℝ)/((StandardOrder.n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/StandardOrder.n < 3/4+1/(2:ℝ)^58)

end OrbitSeven
