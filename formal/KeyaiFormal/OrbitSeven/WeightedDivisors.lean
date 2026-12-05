import KeyaiFormal.OrbitSeven.PointJetLength
import KeyaiFormal.OrbitSeven.RelativeIdeals

open WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators nonZeroDivisors
namespace OrbitSeven.PointJets
open FreePole InfinityChart
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

private theorem weighted_class {ι : Type*} [Fintype ι] (a : ι → W.Point) (w : ι → ℕ) :
    ClassGroup.mk W.FunctionField (∏ i, (pointIdeal W (a i))^(w i)) =
      (Point.toClass (∑ i, (w i) • a i)).toMul := by
  rw [map_prod,map_sum,toMul_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,map_nsmul,toMul_nsmul]
  congr 1
  cases a i with
  | zero => exact map_one _
  | some x y p => rfl

/-- Weighted finite affine divisors give a principal fractional ideal quotient
exactly when their weighted point-group sums agree. -/
theorem weighted_principal_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → W.Point) (b : κ → W.Point) (w : ι → ℕ) (s : κ → ℕ) :
    (∃ F : W.FunctionFieldˣ, (∏ j, (pointIdeal W (b j))^(s j)) *
      toPrincipalIdeal W.CoordinateRing W.FunctionField F = ∏ i, (pointIdeal W (a i))^(w i)) ↔
    ∑ i, (w i) • a i = ∑ j, (s j) • b j := by
  rw [←ClassGroup.mk_eq_mk,weighted_class,weighted_class]
  exact ⟨fun e => Point.toClass_injective (Additive.toMul.injective e.symm),
    fun e => congrArg (fun P : W.Point => (Point.toClass P).toMul) e.symm⟩

omit [DecidableEq K] in
theorem weighted_integral {ι : Type*} [Fintype ι] (a : ι → W.Point) (w : ι → ℕ) :
    ((∏ i, (pointIdeal W (a i))^(w i) : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (∏ i, (pointIntegralIdeal W (a i))^(w i) : Ideal W.CoordinateRing) := by
  change Units.coeHom _ (∏ i, (pointIdeal W (a i))^(w i)) = FractionalIdeal.coeIdealHom _ _ (∏ i, (pointIntegralIdeal W (a i))^(w i))
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,map_pow]
  congr 1
  cases a i with
  | zero => change 1 = FractionalIdeal.coeIdealHom _ _ 1; rw [map_one]
  | some x y p => exact CoordinateRing.XYIdeal'_eq p

/-- Finite rational weighted divisors A and B with disjoint support, equal
total weight and equal group sum are the full affine zero and pole divisors
of an actual function whose germ at O is a unit. -/
theorem weighted_divisor_witness [CharZero K] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → W.Point) (b : κ → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (w : ι → ℕ) (s : κ → ℕ) (weight : ∑ i,w i=∑ j,s j) (sum : ∑ i,w i • a i = ∑ j,s j • b j) :
    ∃ F : W.FunctionFieldˣ, denominatorIdeal W (F:W.FunctionField) = ∏ j, (pointIntegralIdeal W (b j))^(s j) ∧
      denominatorIdeal W (F:W.FunctionField)⁻¹ = ∏ i, (pointIntegralIdeal W (a i))^(w i) ∧
      ∃ (g : (Germ W.a₄ W.a₆)ˣ) (u v : W.CoordinateRing), v ≠ 0 ∧
        IsUnit (restrictAffine W h₁ h₂ h₃ v) ∧
        algebraMap _ _ u = (F:W.FunctionField) * algebraMap W.CoordinateRing W.FunctionField v ∧
        incl _ _ (g:_) * restrictAffine W h₁ h₂ h₃ v = restrictAffine W h₁ h₂ h₃ u := by
  classical
  obtain ⟨F,e⟩ := (weighted_principal_iff W a b w s).mpr sum
  let A := ∏ i,(pointIntegralIdeal W (a i))^(w i)
  let B := ∏ i,(pointIntegralIdeal W (b i))^(s i)
  have hc : IsCoprime A B := by
    apply IsCoprime.prod_left
    intro i _
    apply IsCoprime.prod_right
    intro j _
    haveI := point_maximal W _ (az i)
    haveI := point_maximal W _ (bz j)
    exact (Ideal.isCoprime_of_isMaximal fun eq => Set.disjoint_left.mp dis
      (Set.mem_range_self _) ⟨j,(integrals_inj W eq).symm⟩).pow
  have eq := congrArg Units.val e
  rw [Units.val_mul,weighted_integral,weighted_integral,coe_toPrincipalIdeal,mul_comm] at eq
  obtain ⟨fb,fa⟩ := denominator_pair_of_relative_ideal W A B F hc eq.symm
  refine ⟨F,fb,fa,infinity_unit_of_balanced_lengths W h₁ h₂ h₃ _ F.ne_zero ?_⟩
  rw [fb,fa,(weighted_point_length W b bi bz s).2,(weighted_point_length W a ai az w).2,weight]

end OrbitSeven.PointJets
