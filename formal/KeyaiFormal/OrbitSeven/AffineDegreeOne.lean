import KeyaiFormal.OrbitSeven.AffineCosetSections
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
variable {K : Type*} [Field K] (W : Affine K) [W.IsElliptic]

/-- A colength-one ideal on the smooth affine Weierstrass curve is precisely
the ideal of a rational affine point. This holds over arbitrary ground fields. -/
theorem colength_one_point (I : Ideal W.CoordinateRing)
    (h : Module.finrank K (W.CoordinateRing ⧸ I) = 1) :
    ∃ P : W.Point, P≠0 ∧ I=pointIntegralIdeal W P := by
  let R := W.CoordinateRing
  let Q := R ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  have bij : Function.Bijective (algebraMap K Q) := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h
  let e : K ≃ₐ[K] Q := AlgEquiv.ofBijective (Algebra.ofId K Q) bij
  let f : R →ₐ[K] K := e.symm.toAlgHom.comp q
  let xc := CoordinateRing.mk W (C X)
  let yc := CoordinateRing.mk W Y
  let x := f xc
  let y := f yc
  have cc (k : K) : f (CoordinateRing.mk W (C (C k))) = k := f.commutes k
  have eqn : W.Equation x y := by
    have hp := congrArg f (show CoordinateRing.mk W W.polynomial=0 from AdjoinRoot.mk_self)
    simp only [Affine.polynomial,map_sub,map_add,map_mul,map_pow,map_zero,cc] at hp
    change y^2 + (W.a₁*x+W.a₃)*y - (x^3+W.a₂*x^2+W.a₄*x+W.a₆)=0 at hp
    rw [equation_iff']
    linear_combination hp
  let p := W.equation_iff_nonsingular.mp eqn
  have ker (z : R) : f z=0 ↔ z∈I := by
    change e.symm (q z)=0 ↔ _
    rw [←map_zero e.symm,e.symm.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have le : pointIntegralIdeal W (.some x y p) ≤ I := by
    change Ideal.span {CoordinateRing.XClass W x,CoordinateRing.YClass W (C y)} ≤ I
    rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    constructor
    · apply (ker _).mp
      simp only [CoordinateRing.XClass,map_sub,cc]
      exact sub_self _
    · apply (ker _).mp
      simp only [CoordinateRing.YClass,map_sub,cc]
      exact sub_self _
  have proper : I≠⊤ := by
    intro ht
    have zero := (ker 1).mpr (ht ▸ Submodule.mem_top)
    rw [map_one] at zero
    exact one_ne_zero zero
  exact ⟨.some x y p,Point.some_ne_zero p,((point_maximal W _ (Point.some_ne_zero p)).eq_of_le proper le).symm⟩

theorem colength_one_unique_point [DecidableEq K] (I : Ideal W.CoordinateRing)
    (h : Module.finrank K (W.CoordinateRing ⧸ I) = 1) :
    ∃! P : W.Point, P≠0 ∧ I=pointIntegralIdeal W P := by
  obtain ⟨P,hP,e⟩ := colength_one_point W I h
  exact ⟨P,⟨hP,e⟩,fun _ ⟨_,f⟩ => integrals_inj W (f.symm.trans e)⟩

end OrbitSeven
