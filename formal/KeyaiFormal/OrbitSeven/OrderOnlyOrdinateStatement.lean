import KeyaiFormal.OrbitSeven.StandardCubicModel
import KeyaiFormal.OrbitSeven.CoordinatePrimeCertificate
import KeyaiFormal.OrbitSeven.ScalarPrimeCertificate

open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven
private instance coordinateFieldPrime : Fact IntervalParameters.p.Prime :=
  ⟨CoordinatePrimeCertificate.coordinate_prime⟩
private instance scalarOrderPrime : Fact StandardOrder.n.Prime :=
  ⟨ScalarPrimeCertificate.scalar_order_prime⟩

/-- Only the supplied point's exact order is assumed. Both prime instances
used to give meaning to the formula come from integer certificates. -/
def OrderOnlyOrdinateProbability : Prop :=
  ∀ (G : StandardCubicModel.curve.Point), addOrderOf G=StandardOrder.n →
    ∀ (dec : Option (ZMod IntervalParameters.p) → Bool),
    let h := CubicOrbitAgreement.hits (fun k : ZMod StandardOrder.n =>
      dec (ordinate StandardCubicModel.curve (k.val • G)))
    ((h:ℝ)/((StandardOrder.n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/StandardOrder.n < 3/4+1/(2:ℝ)^58)

end OrbitSeven
