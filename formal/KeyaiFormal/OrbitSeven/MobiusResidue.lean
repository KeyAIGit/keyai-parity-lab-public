import KeyaiFormal.OrbitSeven.MobiusMax
import KeyaiFormal.OrbitSeven.RelativeIdeals
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven
open FreePole InfinityChart
variable {K : Type*} [Field K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

theorem infinity_ratio_nonunit_of_lt {f g : W.CoordinateRing} (hg : g≠0)
    (hlt : (Algebra.norm K[X] f).natDegree < (Algebra.norm K[X] g).natDegree) :
    ∃ z : Germ W.a₄ W.a₆, IsLocalRing.residue _ z=0 ∧
      incl _ _ z * restrictAffine W h₁ h₂ h₃ g=restrictAffine W h₁ h₂ h₃ f ∧
      IsUnit (restrictAffine W h₁ h₂ h₃ g) := by
  by_cases hf : f=0
  · subst f
    obtain ⟨_,_,iu⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ hg hlt.le
    exact ⟨0,map_zero _,by rw [map_zero,zero_mul,map_zero],iu⟩
  obtain ⟨z,eq,iu⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ hg hlt.le
  refine ⟨z,?_,eq,iu⟩
  by_contra hz
  obtain ⟨v,rfl⟩ := (IsLocalRing.residue_ne_zero_iff_isUnit z).mp hz
  apply hlt.not_ge
  apply infinity_ratio_degree_le W h₁ h₂ h₃ hf
  exact ⟨(v⁻¹ : (Germ _ _)ˣ),by rw [←eq,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]⟩

/-- A specified residue of the very same fraction is witnessed on the O-chart,
including the equation on the overlap with the affine function field. -/
def HasResidueAtInfinity (F : W.FunctionField) (c : IsLocalRing.ResidueField (Germ W.a₄ W.a₆)) : Prop :=
  ∃ (z : Germ W.a₄ W.a₆) (u v : W.CoordinateRing), v≠0 ∧ IsUnit (restrictAffine W h₁ h₂ h₃ v) ∧
    algebraMap _ _ u = F * algebraMap W.CoordinateRing W.FunctionField v ∧
    incl _ _ z * restrictAffine W h₁ h₂ h₃ v = restrictAffine W h₁ h₂ h₃ u ∧
    IsLocalRing.residue _ z=c

/-- An imbalance toward affine poles forces a zero at the omitted origin. -/
theorem zero_at_infinity_of_lengths {F : W.FunctionField} (hF : F≠0)
    (lt : affineLength W F⁻¹ < affineLength W F) : HasResidueAtInfinity W h₁ h₂ h₃ F 0 := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  replace hv : v≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have vn : φ v≠0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hv
  have hu : u≠0 := by rintro rfl; rw [map_zero,zero_div] at he; exact hF he.symm
  have inv : φ v/φ u=F⁻¹ := by rw [←he,inv_div]
  have b := length_denominator_add_base W u v hv
  have a := length_denominator_add_base W v u hu
  rw [he] at b
  rw [inv,sup_comm (Ideal.span {v})] at a
  have h : (Algebra.norm K[X] u).natDegree < (Algebra.norm K[X] v).natDegree := by
    dsimp only [affineLength] at lt
    omega
  obtain ⟨z,hz,eq,uv⟩ := infinity_ratio_nonunit_of_lt W h₁ h₂ h₃ hv h
  exact ⟨z,u,v,hv,uv,(div_eq_iff vn).mp he,eq,hz⟩

omit [CharZero K] in
/-- Negating a rational function negates the genuine origin residue. -/
theorem residue_neg {F : W.FunctionField} {c : IsLocalRing.ResidueField (Germ W.a₄ W.a₆)}
    (h : HasResidueAtInfinity W h₁ h₂ h₃ F c) : HasResidueAtInfinity W h₁ h₂ h₃ (-F) (-c) := by
  obtain ⟨z,u,v,hv,iv,field,ov,res⟩ := h
  exact ⟨-z,-u,v,hv,iv,by rw [map_neg,field,neg_mul],
    by rw [map_neg (incl _ _) z,neg_mul,ov,map_neg],
    by rw [map_neg (IsLocalRing.residue (Germ W.a₄ W.a₆)) z,res]⟩

omit [CharZero K] in
/-- A zero at the origin becomes residue +1 under the signed Möbius transform. -/
theorem residue_mobius_zero {F : W.FunctionField} (plus : 1+F≠0)
    (h : HasResidueAtInfinity W h₁ h₂ h₃ F 0) : HasResidueAtInfinity W h₁ h₂ h₃ ((1-F)/(1+F)) 1 := by
  obtain ⟨z,u,v,hv,iv,field,ov,res⟩ := h
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let ρ := restrictAffine W h₁ h₂ h₃
  let ι := incl W.a₄ W.a₆
  have vu : φ v≠0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hv
  change φ u=F*φ v at field
  change ι z * ρ v= ρ u at ov
  have ub : IsUnit (1+z) := (IsLocalRing.residue_ne_zero_iff_isUnit (1+z)).mp (by rw [map_add,map_one,res,add_zero]; exact one_ne_zero)
  let e := ub.unit
  have ze : (e:Germ _ _)=1+z := ub.unit_spec
  have rz : IsLocalRing.residue _ (↑e⁻¹:Germ W.a₄ W.a₆) = 1 := by
    have eq := congrArg (IsLocalRing.residue _) (Units.inv_mul e)
    rw [map_mul,ze,map_add,map_one,res,add_zero,mul_one] at eq
    exact eq
  have fld : φ (v+u)=(1+F)*φ v := by rw [map_add,field]; ring
  have n : v+u≠0 := by intro h; exact (mul_ne_zero plus vu) (fld.symm.trans (h ▸ map_zero _))
  have uover : ρ (v+u)=ι (e:_) * ρ v := by rw [ze,map_add ι,map_one,add_mul,one_mul,ov,map_add]
  refine ⟨(1-z)*↑e⁻¹,v-u,v+u,n,?_,?_,?_,?_⟩
  · change IsUnit (ρ (v+u))
    rw [uover]
    exact (e.isUnit.map ι).mul iv
  · change φ (v-u) = _*φ (v+u)
    rw [map_sub,field,fld,←mul_assoc,div_mul_cancel₀ _ plus]
    ring
  · change ι ((1-z)*↑e⁻¹)*ρ (v+u)=ρ (v-u)
    rw [uover,map_mul,←mul_assoc, mul_assoc (ι (1-z)),←map_mul,Units.inv_mul,map_one,mul_one,
      map_sub,map_one,sub_mul,one_mul,ov,map_sub]
  · rw [map_mul,map_sub,map_one,res,sub_zero,rz,one_mul]

/-- For unequal affine lengths the origin value of the signed separator is
forced, with the sign specifying which of the two divisors meets the origin. -/
theorem mobius_residue_of_unequal_lengths {F : W.FunctionField} (hF : F≠0) (plus : 1+F≠0) :
    (affineLength W F⁻¹ < affineLength W F →
      HasResidueAtInfinity W h₁ h₂ h₃ ((1-F)/(1+F)) 1) ∧
    (affineLength W F < affineLength W F⁻¹ →
      HasResidueAtInfinity W h₁ h₂ h₃ ((1-F)/(1+F)) (-1)) := by
  refine ⟨fun h => residue_mobius_zero W h₁ h₂ h₃ plus (zero_at_infinity_of_lengths W h₁ h₂ h₃ hF h),?_⟩
  intro h
  have ih := zero_at_infinity_of_lengths W h₁ h₂ h₃ (inv_ne_zero hF) (by simpa only [inv_inv] using h)
  have pi : 1+F⁻¹≠0 := by
    intro e
    apply plus
    field_simp [hF] at e
    linear_combination e
  have v := residue_neg W h₁ h₂ h₃ (residue_mobius_zero W h₁ h₂ h₃ pi ih)
  have same : -((1-F⁻¹)/(1+F⁻¹)) = (1-F)/(1+F) := by
    rw [←neg_div]
    apply (div_eq_div_iff pi plus).mpr
    field_simp [hF]
    ring
  rwa [same] at v
end OrbitSeven
