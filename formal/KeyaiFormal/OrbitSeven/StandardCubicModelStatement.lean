import KeyaiFormal.OrbitSeven.StandardCubicModel

open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven

/-- The complete list of external parameter facts consists of primality of
the two SEC 2 integers and the two orders on its y²=x³+7 curve. -/
def LiteralStandardOrdinateProbability : Prop :=
  ∀ [Fact IntervalParameters.p.Prime] [Fact StandardOrder.n.Prime]
    (G : StandardCubicModel.curve.Point), addOrderOf G=StandardOrder.n →
    Nat.card StandardCubicModel.curve.Point=StandardOrder.n →
    ∀ (dec : Option (ZMod IntervalParameters.p) → Bool),
    let h := CubicOrbitAgreement.hits (fun k : ZMod StandardOrder.n =>
      dec (ordinate StandardCubicModel.curve (k.val • G)))
    ((h:ℝ)/((StandardOrder.n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/StandardOrder.n < 3/4+1/(2:ℝ)^58)

end OrbitSeven
