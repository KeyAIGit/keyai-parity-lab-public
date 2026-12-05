import KeyaiFormal.OrbitSeven.InfinityChart
import KeyaiFormal.OrbitSeven.OddNormalForm
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven.InfinityChart

variable {K : Type*} [Field K]
abbrev puncture {R : Type*} [CommRing R] (t : R) := Localization.Away t
private abbrev punctureRing {R : Type*} [CommRing R] (t : R) : CommRing (puncture t) :=
  inferInstance
abbrev Outside (a b : K) := puncture (param a b)
scoped instance (a b : K) : CommRing (Outside a b) := punctureRing (param a b)
abbrev incl (a b : K) := algebraMap (Germ a b) (Outside a b)
abbrev coeffMap (a b : K) : K →+* Outside a b :=
  (incl a b).comp ((toGerm a b).comp MvPolynomial.C)
abbrev T (a b : K) := incl a b (param a b)
abbrev Z (a b : K) := incl a b (zcoord a b)
abbrev U (a b : K) := incl a b (factor a b)
abbrev V (a b : K) : Outside a b := IsLocalization.Away.invSelf (param a b)
def xAffine (a b : K) := U a b * V a b ^ 2
def yAffine (a b : K) := U a b * V a b ^ 3

private theorem parameter_inverse (a b : K) : T a b * V a b = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem scaled_x (a b : K) : T a b ^ 2 * xAffine a b = U a b := by
  calc
    _ = U a b * (T a b * V a b)^2 := by unfold xAffine; ring
    _ = _ := by rw [parameter_inverse]; simp

theorem scaled_y (a b : K) : T a b ^ 3 * yAffine a b = U a b := by
  calc
    _ = U a b * (T a b * V a b)^3 := by unfold yAffine; ring
    _ = _ := by rw [parameter_inverse]; simp

private theorem homogenized {R : Type*} [CommRing R] {t z y a b : R}
    (hz : z*y=1) (he : z*(1-z*(a*t+b*z))=t^3) :
    y^2 = (t*y)^3 + a*(t*y) + b := by
  linear_combination y^3 * he + (-y^2+a*t*y*(z*y+1)+b*((z*y)^2+z*y+1))*hz

theorem affine_equation (a b : K) :
    yAffine a b ^ 2 = xAffine a b ^ 3 + coeffMap a b a * xAffine a b + coeffMap a b b := by
  have he : Z a b * U a b = T a b ^ 3 := by
    simpa only [map_mul,map_pow] using congrArg (incl a b) (parameter_equation a b)
  have hz : Z a b * yAffine a b = 1 := by
    unfold yAffine
    rw [← mul_assoc, he, ← mul_pow, parameter_inverse, one_pow]
  have hxy : T a b * yAffine a b = xAffine a b := by
    calc
      _ = (T a b * V a b) * xAffine a b := by unfold xAffine yAffine; ring
      _ = _ := by rw [parameter_inverse,one_mul]
  have he' : Z a b * (1-Z a b*(coeffMap a b a*T a b + coeffMap a b b*Z a b)) = T a b^3 := by
    simpa only [U, T, Z, param, zcoord, factor, map_sub, map_one, map_mul, map_add, coeffMap,
      RingHom.comp_apply] using he
  simpa only [hxy] using homogenized hz he'

/-- Restriction from the affine Weierstrass chart to the punctured local chart. -/
def restrictAffine (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    W.CoordinateRing →+* Outside W.a₄ W.a₆ :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (coeffMap W.a₄ W.a₆) (xAffine W.a₄ W.a₆))
    (yAffine W.a₄ W.a₆) (by
      simp only [Affine.polynomial, h₁, h₂, h₃, map_zero, zero_mul,
        eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom, eval₂_add, eval₂_mul,
        add_zero]
      exact sub_eq_zero.mpr (affine_equation _ _))

theorem restrict_pure (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (q : K[X]) :
    restrictAffine W h₁ h₂ h₃ (q • CoordinateRing.mk W Y) =
      q.eval₂ (coeffMap W.a₄ W.a₆) (xAffine W.a₄ W.a₆) * yAffine W.a₄ W.a₆ := by
  rw [CoordinateRing.smul,map_mul]
  simp only [restrictAffine, CoordinateRing.mk, AdjoinRoot.lift_mk, eval₂_C, eval₂_X,
    coe_eval₂RingHom]

end OrbitSeven.InfinityChart
