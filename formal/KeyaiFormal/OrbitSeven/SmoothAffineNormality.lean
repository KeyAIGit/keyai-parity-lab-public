import KeyaiFormal.OrbitSeven.QuadraticFractions
import KeyaiFormal.OrbitSeven.FunctionFieldReflection
import KeyaiFormal.OrbitSeven.QuadraticNormality

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate RatFunc
namespace OrbitSeven.QuadraticNormality
open QuadraticFractions FreePole
variable {K : Type*} [Field K] (W : Affine K)

/-- The coordinate ring of a smooth short Weierstrass curve is integrally
closed, by the explicit quadratic presentation over the abscissa line. -/
theorem smooth_affine_normal_of_two_ne_zero [W.IsElliptic] (h2 : (2:K)≠0)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    IsIntegrallyClosed W.CoordinateRing := by
  classical
  letI := Module.Free.of_basis (CoordinateRing.basis W)
  letI := Module.Finite.of_basis (CoordinateRing.basis W)
  letI : FaithfulSMul K[X] W.FunctionField := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (by rw [IsScalarTower.algebraMap_eq K[X] W.CoordinateRing W.FunctionField]
        exact (IsFractionRing.injective W.CoordinateRing W.FunctionField).comp
          (FaithfulSMul.algebraMap_injective K[X] W.CoordinateRing))
  let χ := algebraMap K[X] (RatFunc K)
  let φ := algebraMap (RatFunc K) W.FunctionField
  let ψ := algebraMap K[X] W.FunctionField
  let y := affineY W
  let h : K[X] := X^3 + C W.a₄*X+C W.a₆
  have hy : y^2=ψ h := by
    have e := xy_equation W h₁ h₂ h₃
    simp only [h,map_pow,map_add,map_mul]
    exact e
  have tower (p : K[X]) : φ (χ p)=poly W p := by
    exact (IsScalarTower.algebraMap_apply K[X] (RatFunc K) W.FunctionField p).symm.trans
      (IsScalarTower.algebraMap_apply K[X] W.CoordinateRing W.FunctionField p)
  let c := functionFieldReflection W h₁ h₃
  have cpoly (p : K[X]) : c (poly W p)=poly W p := by
    change c (ψ p)=ψ p
    exact c.commutes p
  have cy : c y= -y := by
    change functionFieldReflection W h₁ h₃ (algebraMap _ _ (CoordinateRing.mk W Y)) = _
    exact reflection_y W h₁ h₃
  apply (isIntegrallyClosed_iff W.FunctionField).mpr
  intro F hF
  obtain ⟨p,q,d,_,dn,he⟩ := exists_presentation W F
  let r := χ p / χ d
  let s := χ q / χ d
  have er : φ r=poly W p/poly W d := by dsimp [r]; rw [map_div₀,tower,tower]
  have es : φ s=poly W q/poly W d := by dsimp [s]; rw [map_div₀,tower,tower]
  have eF : φ r + φ s*y = F := by
    rw [er,es,he]
    dsimp only [y]
    ring
  have intF : IsIntegral K[X] F := isIntegral_trans F hF
  have cref : φ r-φ s*y = c F := by
    rw [er,es,he,map_div₀,map_add,map_mul,cpoly,cpoly,cpoly]
    change _ = (_ + _ * c y)/_
    rw [cy]
    ring
  obtain ⟨⟨a,ea⟩,⟨b,eb⟩⟩ := coefficients_of_integral_conjugates_of_two_ne_zero h2 h (short_cubic_squarefree W h₁ h₂ h₃)
    y hy r s (eF.symm ▸ intF) (cref.symm ▸ intF.map c.toAlgHom)
  refine ⟨a • (1:W.CoordinateRing) + b • CoordinateRing.mk W Y,?_⟩
  rw [←eF,←ea,←eb,tower,tower,CoordinateRing.smul,CoordinateRing.smul,mul_one,map_add,map_mul]
  rfl

theorem smooth_affine_normal {K : Type*} [Field K] [CharZero K] (W : Affine K)
    [W.IsElliptic] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    IsIntegrallyClosed W.CoordinateRing :=
  smooth_affine_normal_of_two_ne_zero W (by norm_num) h₁ h₂ h₃

end OrbitSeven.QuadraticNormality
