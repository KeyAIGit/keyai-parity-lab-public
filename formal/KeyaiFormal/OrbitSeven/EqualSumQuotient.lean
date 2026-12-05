import KeyaiFormal.OrbitSeven.PrescribedDivisors
import KeyaiFormal.OrbitSeven.RelativeIdeals

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable {ι : Type*} [Fintype ι]

omit [DecidableEq K] in
theorem product_coe (b : ι → W.Point) :
    (((∏ i,pointIdeal W (b i)) : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (∏ i,pointIntegralIdeal W (b i) : Ideal W.CoordinateRing) := by
  change Units.coeHom _ (∏ i,pointIdeal W (b i)) = FractionalIdeal.coeIdealHom _ _ (∏ i,pointIntegralIdeal W (b i))
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases b i with
  | zero => change 1 = FractionalIdeal.coeIdealHom _ _ 1; rw [map_one]
  | some x y p => exact CoordinateRing.XYIdeal'_eq p

theorem relative_quotient (a b : ι → W.Point) (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0)
    (dis : Disjoint (Set.range a) (Set.range b)) (h : ∑ i,a i = ∑ i,b i) :
    ∃ F : W.FunctionFieldˣ,
      denominatorIdeal W (F:W.FunctionField) = ∏ i,pointIntegralIdeal W (b i) ∧
      denominatorIdeal W (F:W.FunctionField)⁻¹ = ∏ i,pointIntegralIdeal W (a i) ∧
      BalancedFibres.Prescribes W a b ((1-(F:W.FunctionField))/(1+F)) := by
  classical
  obtain ⟨f,hf⟩ := principal_ratio_of_sum_eq W Finset.univ Finset.univ a b h
  let A := ∏ i,pointIntegralIdeal W (a i)
  let B := ∏ i,pointIntegralIdeal W (b i)
  have hc : IsCoprime A B := by
    apply IsCoprime.prod_left
    intro i _
    apply IsCoprime.prod_right
    intro j _
    haveI := point_maximal W _ (az i)
    haveI := point_maximal W _ (bz j)
    exact Ideal.isCoprime_of_isMaximal fun e =>
      Set.disjoint_left.mp dis (Set.mem_range_self _) ⟨j,(integrals_inj W e).symm⟩
  have eq := congrArg Units.val hf
  rw [Units.val_mul,product_coe,product_coe,coe_toPrincipalIdeal,mul_comm] at eq
  obtain ⟨hd,hn⟩ := denominator_pair_of_relative_ideal W A B f hc eq.symm
  exact ⟨f,hd,hn,mobius_values W a b az bz dis _ f.ne_zero hd hn⟩

theorem balanced_degrees (a b : ι → W.Point) (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (F : W.FunctionFieldˣ)
    (hd : denominatorIdeal W (F:W.FunctionField) = ∏ i,pointIntegralIdeal W (b i))
    (hn : denominatorIdeal W (F:W.FunctionField)⁻¹ = ∏ i,pointIntegralIdeal W (a i))
    (u v : W.CoordinateRing) (hv : v≠0)
    (he : algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v = F) :
    (Algebra.norm K[X] u).natDegree = (Algebra.norm K[X] v).natDegree := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have hu : u≠0 := by rintro rfl; rw [map_zero,zero_div] at he; exact F.ne_zero he.symm
  have hq : Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W (F:W.FunctionField)) =
      Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W (F:W.FunctionField)⁻¹) := by
    rw [hd,hn,(quotientProductEquiv W b bi bz).toLinearEquiv.finrank_eq,
      (quotientProductEquiv W a ai az).toLinearEquiv.finrank_eq]
  have l := length_denominator_add_base W u v hv
  have r := length_denominator_add_base W v u hu
  rw [he,hq] at l
  have he' : φ v / φ u = (F:W.FunctionField)⁻¹ := by rw [←he,inv_div]
  rw [he',sup_comm (Ideal.span {v})] at r
  exact r.symm.trans l

end OrbitSeven.PrescribedDivisors
