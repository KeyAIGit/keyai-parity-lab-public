import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Spectrum.Maximal.Localization

namespace OrbitSeven

variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)

/-- Regularity at every closed point of the affine Weierstrass chart:
the function belongs to the localization at each maximal ideal. -/
def RegularOnAffineChart (f : W.FunctionField) : Prop :=
  ∀ v : MaximalSpectrum W.CoordinateRing,
    f ∈ Localization.subalgebra.ofField W.FunctionField _ v.asIdeal.primeCompl_le_nonZeroDivisors

/-- A rational function regular on the affine chart is represented there by an
element of the affine coordinate ring, and conversely. -/
theorem regularOnAffineChart_iff (f : W.FunctionField) :
    RegularOnAffineChart W f ↔
      ∃ a : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField a = f := by
  change (∀ v : MaximalSpectrum W.CoordinateRing, f ∈ _) ↔ _
  rw [← Algebra.mem_iInf, MaximalSpectrum.iInf_localization_eq_bot W.CoordinateRing W.FunctionField,
    Algebra.mem_bot]
  rfl

end OrbitSeven
