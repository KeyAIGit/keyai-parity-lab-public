import KeyaiFormal.OrbitSeven.OddValues
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven.QuadraticNormality
variable {K : Type*} [Field K] (W : Affine K) (h₁ : W.a₁=0) (h₃ : W.a₃=0)

noncomputable def coordinateReflection : W.CoordinateRing ≃ₐ[K[X]] W.CoordinateRing :=
  AlgEquiv.ofAlgHom (reflectY W h₁ h₃) (reflectY W h₁ h₃)
    (AlgHom.ext (fun z => reflectY_involutive W h₁ h₃ z))
    (AlgHom.ext (fun z => reflectY_involutive W h₁ h₃ z))

/-- Inversion of the ordinate extends to a base-polynomial algebra automorphism of
the full function field. -/
noncomputable def functionFieldReflection : W.FunctionField ≃ₐ[K[X]] W.FunctionField :=
  IsFractionRing.algEquivOfAlgEquiv (coordinateReflection W h₁ h₃)

@[simp] theorem reflection_of_coordinate (z : W.CoordinateRing) :
    functionFieldReflection W h₁ h₃ (algebraMap _ W.FunctionField z) =
      algebraMap _ W.FunctionField (reflectY W h₁ h₃ z) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _

theorem reflection_y : functionFieldReflection W h₁ h₃
    (algebraMap _ W.FunctionField (CoordinateRing.mk W Y)) =
      -algebraMap _ W.FunctionField (CoordinateRing.mk W Y) := by
  rw [reflection_of_coordinate,reflectY_ordinate,map_neg]

theorem reflection_involutive (z : W.FunctionField) :
    functionFieldReflection W h₁ h₃ (functionFieldReflection W h₁ h₃ z) = z := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective W.CoordinateRing z
  rw [map_div₀,map_div₀,reflection_of_coordinate,reflection_of_coordinate,
    reflection_of_coordinate,reflection_of_coordinate,reflectY_involutive,reflectY_involutive]

/-- Any chosen compatible inclusion of the rational x-line is fixed pointwise. -/
theorem reflection_ratFunc [Algebra (RatFunc K) W.FunctionField]
    [IsScalarTower K[X] (RatFunc K) W.FunctionField] (r : RatFunc K) :
    functionFieldReflection W h₁ h₃ (algebraMap (RatFunc K) W.FunctionField r) =
      algebraMap (RatFunc K) W.FunctionField r := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective K[X] r
  rw [map_div₀,map_div₀,←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply,
    AlgEquiv.commutes,AlgEquiv.commutes]

/-- In particular, the sum and difference of an integral element and its
reflection are both integral over the polynomial base, before normalization. -/
theorem integral_trace_difference {z : W.FunctionField} (hz : IsIntegral K[X] z) :
    IsIntegral K[X] (z+functionFieldReflection W h₁ h₃ z) ∧
    IsIntegral K[X] (z-functionFieldReflection W h₁ h₃ z) :=
  ⟨hz.add (hz.map (functionFieldReflection W h₁ h₃).toAlgHom),
   hz.sub (hz.map (functionFieldReflection W h₁ h₃).toAlgHom)⟩

end OrbitSeven.QuadraticNormality
