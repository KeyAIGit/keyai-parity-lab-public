import KeyaiFormal.OrbitSeven.FreePole

/-! The ratio of two nonvertical line sections extends as a unit at the point
at infinity. For chord over reflected chord its value there is one. -/
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OrbitSeven.InfinityChart
open scoped OrbitSeven.InfinityChart Polynomial.Bivariate
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K]

private theorem coordinates_residue (a b : K) :
    IsLocalRing.residue (Germ a b) (param a b) = 0 ∧
      IsLocalRing.residue (Germ a b) (zcoord a b) = 0 := by
  let m := IsLocalRing.maximalIdeal (Germ a b)
  have ht : param a b ∈ m := by
    change _ ∈ IsLocalRing.maximalIdeal _
    rw [maximalIdeal_generated_by_parameter]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h₃ : param a b ^ 3 ∈ m := m.pow_mem_of_mem ht 3 (by decide)
  rw [← parameter_equation] at h₃
  have hz : zcoord a b ∈ m := by
    rcases (show m.IsPrime from inferInstance).mem_or_mem h₃ with hz | hu
    · exact hz
    · exact ((IsLocalRing.mem_maximalIdeal _).mp hu (factor_isUnit a b)).elim
  exact ⟨(IsLocalRing.residue_eq_zero_iff _).mpr ht,(IsLocalRing.residue_eq_zero_iff _).mpr hz⟩

/-- In the chart Y=1, the section of Y+sX+tZ is 1+s(X/Y)+t(Z/Y). -/
def chartLine (a b s t : K) : Germ a b :=
  1 + toGerm a b (MvPolynomial.C s) * param a b + toGerm a b (MvPolynomial.C t) * zcoord a b

theorem chartLine_residue (a b s t : K) :
    IsLocalRing.residue (Germ a b) (chartLine a b s t) = 1 := by
  simp [chartLine,(coordinates_residue a b).1,(coordinates_residue a b).2]

theorem chartLine_unit (a b s t : K) : IsUnit (chartLine a b s t) :=
  (IsLocalRing.residue_ne_zero_iff_isUnit (chartLine a b s t)).mp
    (by rw [chartLine_residue]; exact one_ne_zero)

private theorem z_y (a b : K) : Z a b * yAffine a b = 1 := by
  have hx : Z a b * U a b = T a b ^ 3 := by
    simpa only [map_mul,map_pow] using congrArg (incl a b) (parameter_equation a b)
  unfold yAffine
  rw [← mul_assoc,hx,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow]

private theorem t_y (a b : K) : T a b * yAffine a b = xAffine a b := by
  calc
    _ = (T a b * V a b) * xAffine a b := by unfold xAffine yAffine; ring
    _ = _ := by rw [IsLocalization.Away.mul_invSelf,one_mul]

theorem chartLine_on_overlap (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (s t : K) :
    incl W.a₄ W.a₆ (chartLine W.a₄ W.a₆ s t) * yAffine W.a₄ W.a₆ =
      restrictAffine W h₁ h₂ h₃ (line W s t) := by
  let a := W.a₄
  let b := W.a₆
  have hr : restrictAffine W h₁ h₂ h₃ (line W s t) =
      (coeffMap a b s * xAffine a b + coeffMap a b t) + yAffine a b := by
    simp only [line,CoordinateRing.smul,map_add,map_mul,map_one,mul_one,one_mul,
      restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,eval₂_X,coe_eval₂RingHom,a,b]
  rw [hr]
  simp only [chartLine,map_add,map_one,map_mul]
  change (1 + coeffMap a b s * T a b + coeffMap a b t * Z a b) * yAffine a b = _
  linear_combination coeffMap a b s * t_y a b + coeffMap a b t * z_y a b

/-- A regular germ at O with residue one represents the rational quotient. The
identity on the punctured overlap is denominator-cleared in the actual chart. -/
theorem chord_at_infinity (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (s t : K) :
    ∃ g : Germ W.a₄ W.a₆, IsUnit g ∧ IsLocalRing.residue _ g = 1 ∧
      incl _ _ g * restrictAffine W h₁ h₂ h₃ (line W s t) =
      restrictAffine W h₁ h₂ h₃ (line W (-s) (-t)) := by
  let a := W.a₄
  let b := W.a₆
  let u := (chartLine_unit a b s t).unit
  let v := (chartLine_unit a b (-s) (-t)).unit
  let g : Germ a b := ↑(v/u)
  have hu : (u:Germ a b) = chartLine a b s t := IsUnit.unit_spec _
  have hv : (v:Germ a b) = chartLine a b (-s) (-t) := IsUnit.unit_spec _
  have hg : g * chartLine a b s t = chartLine a b (-s) (-t) := by
    rw [←hu,←hv]
    change (↑(v/u) : Germ a b) * ↑u = ↑v
    rw [← Units.val_mul,div_mul_cancel]
  refine ⟨g,Units.isUnit _,?_,?_⟩
  · have e := congrArg (IsLocalRing.residue _) hg
    simpa only [map_mul,chartLine_residue,mul_one] using e
  · rw [← chartLine_on_overlap,← chartLine_on_overlap,← mul_assoc,← map_mul,hg]

end OrbitSeven.FreePole
