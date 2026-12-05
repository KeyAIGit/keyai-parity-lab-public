import KeyaiFormal.OrbitSeven.WeightedDivisors
import KeyaiFormal.OrbitSeven.EqualSumNecessity

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors BigOperators
namespace OrbitSeven.PointJets
open FreePole InfinityChart
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- The prescribed weighted rational affine zeros and poles of a projective
function that is a unit at O have both equal total degrees and equal sums in
the elliptic point group. These conditions are also sufficient. -/
theorem weighted_projective_iff (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → W.Point) (b : κ → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (w : ι → ℕ) (s : κ → ℕ) :
    (∃ F : W.FunctionFieldˣ, denominatorIdeal W (F:W.FunctionField) = ∏ j, (pointIntegralIdeal W (b j))^(s j) ∧
      denominatorIdeal W (F:W.FunctionField)⁻¹ = ∏ i, (pointIntegralIdeal W (a i))^(w i) ∧
      ∃ (g : (Germ W.a₄ W.a₆)ˣ) (u v : W.CoordinateRing), v ≠ 0 ∧
        IsUnit (restrictAffine W h₁ h₂ h₃ v) ∧
        algebraMap _ _ u = (F:W.FunctionField) * algebraMap W.CoordinateRing W.FunctionField v ∧
        incl _ _ (g:_) * restrictAffine W h₁ h₂ h₃ v = restrictAffine W h₁ h₂ h₃ u) ↔
      (∑ i,w i=∑ j,s j) ∧ (∑ i,w i • a i = ∑ j,s j • b j) := by
  constructor
  · rintro ⟨F,fb,fa,g,u,v,hv,_,he,eg⟩
    constructor
    · let φ := algebraMap W.CoordinateRing W.FunctionField
      have nz {z : W.CoordinateRing} (h : z≠0) : φ z≠0 := by
        simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne h
      have hu : u≠0 := by
        rintro rfl
        exact (mul_ne_zero F.ne_zero (nz hv)) (he.symm.trans (map_zero φ))
      have fr : φ u/φ v=F := (div_eq_iff (nz hv)).mpr he
      have fr' : φ v/φ u=(F:W.FunctionField)⁻¹ := by rw [←fr,inv_div]
      have d₁ := infinity_ratio_degree_le W h₁ h₂ h₃ hv ⟨g,eg⟩
      have d₂ := infinity_ratio_degree_le W h₁ h₂ h₃ (f:=v) hu ⟨(g⁻¹ : (Germ _ _)ˣ),by
        rw [←eg,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]⟩
      have d := le_antisymm d₁ d₂
      have n := length_denominator_add_base W u v hv
      have m := length_denominator_add_base W v u hu
      rw [fr,fb,(weighted_point_length W b bi bz s).2] at n
      rw [fr',fa,(weighted_point_length W a ai az w).2,sup_comm (Ideal.span {v}),d] at m
      omega
    · have e := PrescribedDivisors.inverse_denominator_principal W F
      rw [fa,fb] at e
      apply (weighted_principal_iff W a b w s).mp
      refine ⟨F,Units.ext ?_⟩
      rw [Units.val_mul,weighted_integral,weighted_integral,coe_toPrincipalIdeal,mul_comm]
      exact e.symm
  · rintro ⟨degree,sum⟩
    exact weighted_divisor_witness W h₁ h₂ h₃ a b ai bi az bz dis w s degree sum

end OrbitSeven.PointJets
