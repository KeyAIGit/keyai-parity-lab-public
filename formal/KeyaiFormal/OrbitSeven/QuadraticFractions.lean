import KeyaiFormal.OrbitSeven.NormalSumNecessity
import KeyaiFormal.OrbitSeven.FreePoleUpper

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate nonZeroDivisors
namespace OrbitSeven.QuadraticFractions
variable {K : Type*} [Field K] (W : Affine K)

def poly (p : K[X]) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (algebraMap K[X] W.CoordinateRing p)

/-- Every fraction has a presentation with polynomial denominator and
numerator linear in y, by clearing the quadratic norm. -/
theorem exists_presentation (F : W.FunctionField) :
    ∃ p q d : K[X], d≠0 ∧ poly W d ≠ 0 ∧
      F=(poly W p + poly W q * FreePole.affineY W)/poly W d := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  obtain ⟨u,v,hn,hf⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  have vn := mem_nonZeroDivisors_iff_ne_zero.mp hn
  obtain ⟨a,b,he⟩ := CoordinateRing.exists_smul_basis_eq v
  let d := Algebra.norm K[X] v
  have dn : d≠0 := (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr vn
  let w := CoordinateRing.mk W (C a + C b * (-(Y : K[X][Y]) - C (C W.a₁ * X + C W.a₃)))
  have eq : algebraMap K[X] W.CoordinateRing d = v*w := by
    dsimp only [d,w]
    change AdjoinRoot.of W.polynomial _ = _
    rw [←he,CoordinateRing.coe_norm_smul_basis,map_mul]
    rw [CoordinateRing.smul,CoordinateRing.smul,mul_one]
    simp only [map_add,map_mul]
  have pn : poly W d ≠ 0 := by
    intro h
    have h₀ := IsFractionRing.injective _ W.FunctionField (h.trans (map_zero φ).symm)
    apply dn
    apply (CoordinateRing.smul_basis_eq_zero (W':=W) (p:=d) (q:=0) ?_).1
    rw [zero_smul,add_zero,CoordinateRing.smul,mul_one]
    exact h₀
  obtain ⟨p,q,pq⟩ := CoordinateRing.exists_smul_basis_eq (u*w)
  refine ⟨p,q,d,dn,pn,?_⟩
  have nz : φ v ≠ 0 := fun h => vn (IsFractionRing.injective _ W.FunctionField (h.trans (map_zero φ).symm))
  apply (eq_div_iff pn).mpr
  have eh : φ v * φ w=poly W d := (map_mul φ v w).symm.trans (congrArg φ eq.symm)
  rw [←eh,←hf]
  change φ u/φ v*(φ v*φ w)=_
  rw [←mul_assoc,div_mul_cancel₀ _ nz,←map_mul,←pq]
  simp only [CoordinateRing.smul,map_add,map_mul,mul_one]
  rfl

end OrbitSeven.QuadraticFractions
