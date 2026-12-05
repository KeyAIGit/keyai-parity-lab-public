import KeyaiFormal.OrbitSeven.DenominatorLength

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven
open FreePole InfinityChart

variable {K : Type*} [Field K] (W : Affine K)

/-- Clearing the affine denominator of a ratio of two comaximal integral ideals
    recovers the denominator ideal itself, whether or not either ideal is principal. -/
theorem denominator_of_relative_ideal (A B : Ideal W.CoordinateRing) (F : W.FunctionField)
    (hc : IsCoprime A B)
    (he : (A : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      FractionalIdeal.spanSingleton W.CoordinateRing⁰ F * (B : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) :
    denominatorIdeal W F = B := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have h := FractionalIdeal.eq_spanSingleton_mul.mp he
  obtain ⟨a,ha,b,hb,e⟩ := Ideal.isCoprime_iff_exists.mp hc
  obtain ⟨y,hy,ey⟩ := h.1 _ (FractionalIdeal.mem_coeIdeal_of_mem _ ha)
  obtain ⟨t,ht,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  change F * φ t = φ a at ey
  ext x
  constructor
  · rintro ⟨z,hz⟩
    change φ z = φ x * F at hz
    have eq : x*a=z*t := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
      change φ (x*a)=φ (z*t)
      rw [map_mul,map_mul,← ey,hz,mul_assoc])
    have hx : x=x*a+x*b := by rw [← mul_add,e,mul_one]
    rw [hx,eq]
    exact B.add_mem (B.mul_mem_left z ht) (B.mul_mem_left x hb)
  · intro hx
    obtain ⟨z,_,hz⟩ := (FractionalIdeal.mem_coeIdeal _).mp (h.2 _ (FractionalIdeal.mem_coeIdeal_of_mem _ hx))
    refine ⟨z,?_⟩
    simpa only [mul_comm F] using hz

/-- Denominators of a nonzero function and its inverse are the two original
    coprime ideals, with orientations exchanged. -/
theorem denominator_pair_of_relative_ideal (A B : Ideal W.CoordinateRing) (F : W.FunctionFieldˣ)
    (hc : IsCoprime A B)
    (he : (A : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
      FractionalIdeal.spanSingleton W.CoordinateRing⁰ (F : W.FunctionField) *
        (B : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) :
    denominatorIdeal W (F : W.FunctionField) = B ∧ denominatorIdeal W (F : W.FunctionField)⁻¹ = A := by
  refine ⟨denominator_of_relative_ideal W A B _ hc he,denominator_of_relative_ideal W B A _ hc.symm ?_⟩
  rw [he,← mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,inv_mul_cancel₀ F.ne_zero,
    FractionalIdeal.spanSingleton_one,one_mul]

/-- Equal affine polar and zero lengths force the ratio to have a unit germ
    at infinity. The witness includes a presentation shared with the field element. -/
theorem infinity_unit_of_balanced_lengths [CharZero K] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (F : W.FunctionField) (hF : F≠0)
    (h : Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F) =
      Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F⁻¹)) :
    ∃ (g : (Germ W.a₄ W.a₆)ˣ) (a b : W.CoordinateRing), b ≠ 0 ∧
      IsUnit (restrictAffine W h₁ h₂ h₃ b) ∧
      algebraMap _ _ a = F * algebraMap W.CoordinateRing W.FunctionField b ∧
      incl _ _ (g:_) * restrictAffine W h₁ h₂ h₃ b = restrictAffine W h₁ h₂ h₃ a := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  replace hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have bn : φ b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb
  have fr : φ a / φ b = F := eq
  have ha : a≠0 := by rintro rfl; rw [map_zero,zero_div] at fr; exact hF fr.symm
  have er : φ b / φ a = F⁻¹ := by rw [← fr,inv_div]
  have h₀ := length_denominator_add_base W a b hb
  have h₁' := length_denominator_add_base W b a ha
  rw [fr,h] at h₀
  rw [er,sup_comm (Ideal.span {b})] at h₁'
  obtain ⟨g,eg,unit⟩ := infinity_ratio_of_equal_degree W h₁ h₂ h₃ ha hb (h₁'.symm.trans h₀)
  exact ⟨g,a,b,hb,unit,(div_eq_iff bn).mp fr,eg⟩

end OrbitSeven
