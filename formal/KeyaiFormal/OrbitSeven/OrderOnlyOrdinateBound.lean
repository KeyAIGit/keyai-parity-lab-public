import KeyaiFormal.OrbitSeven.StandardCubicModel
import KeyaiFormal.OrbitSeven.ScalarPrimeCertificate
import KeyaiFormal.OrbitSeven.CoordinatePrimeCertificate
import KeyaiFormal.OrbitSeven.RationalPointCount
import KeyaiFormal.OrbitSeven.UniqueLargePrimeOrbit

/-! The verified prime parameters and a coarse point count suffice to
deduce cubic stability for any point of the published scalar order. -/
open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven.StandardCubicModel
open IntervalParameters StandardOrder CubicOrbitAgreement

private instance coordinateFieldPrime : Fact p.Prime := ⟨CoordinatePrimeCertificate.coordinate_prime⟩
private instance scalarOrderPrime : Fact n.Prime := ⟨ScalarPrimeCertificate.scalar_order_prime⟩

/-- Universal specialization to this literal curve. The single point-specific
hypothesis is its additive order. No generator coordinates, cardinality
identity, or explicit value of the automorphism on the generator is needed. -/
theorem ordinate_probability_of_order (G : curve.Point) (ord : addOrderOf G=n)
    (dec : Option (ZMod p) → Bool) :
    let h := hits (fun k : ZMod n => dec (ordinate curve (k.val • G)))
    ((h:ℝ)/((n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/n < 3/4+1/(2:ℝ)^58) := by
  letI : Finite curve.Point := finite_rational_points curve
  have bound := card_le_three_field_add_one curve rfl rfl rfl
  rw [Nat.card_eq_fintype_card (α:=ZMod p), ZMod.card] at bound
  have small := bound.trans_lt (show 3*p+1<n^2 by decide)
  obtain ⟨z,hz,hprim⟩ := cubic_root
  have ht : (2:ZMod p)≠0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by decide : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  let ρ := cubeRotation curve rfl rfl rfl rfl z hz
  have stable := LargePrimeOrbit.automorphism_mem ScalarPrimeCertificate.scalar_order_prime
    small G ord ρ
  exact standard_ordinate_probability_lt curve rfl rfl rfl rfl ht z hz hprim G ord stable dec

end OrbitSeven.StandardCubicModel
