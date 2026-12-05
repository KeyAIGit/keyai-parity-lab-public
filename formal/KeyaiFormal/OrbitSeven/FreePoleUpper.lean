import KeyaiFormal.OrbitSeven.FreePoleLower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A matching upper bound for the field-extension degree of the explicit
separator: x generates the function field over K(F) and satisfies a cubic. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K] (W : Affine K)

private def affineY : W.FunctionField :=
  algebraMap _ _ (CoordinateRing.mk W Y)

private theorem Y_ne_zero : affineY W ≠ 0 := by
  intro h
  have hc := IsFractionRing.injective W.CoordinateRing W.FunctionField (h.trans (map_zero _).symm)
  have hd : CoordinateRing.mk W Y = line W 0 0 := by simp [line]
  exact line_ne_zero W 0 0 (hd ▸ hc)

private theorem xy_equation (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    affineY W ^ 2 = affineX W ^ 3 + algebraMap K W.FunctionField W.a₄ * affineX W +
      algebraMap K W.FunctionField W.a₆ := by
  have he := congrArg (algebraMap W.CoordinateRing W.FunctionField)
    (show CoordinateRing.mk W W.polynomial = 0 from AdjoinRoot.mk_self)
  simp only [Affine.polynomial,h₁,h₂,h₃,map_zero,zero_mul,add_zero,
    map_sub,map_add,map_mul,map_pow] at he
  exact sub_eq_zero.mp he

private theorem separator_times_ordinate (s t : K) : separator W s t * affineY W =
    algebraMap K W.FunctionField s * affineX W + algebraMap K W.FunctionField t := by
  change _ / affineY W * affineY W = _
  rw [div_mul_cancel₀ _ (Y_ne_zero W)]
  change algebraMap W.CoordinateRing W.FunctionField ((C s * X + C t) • 1) = _
  rw [CoordinateRing.smul,mul_one]
  simp only [map_add,map_mul]
  rfl

private theorem affine_mem (B : Type*) [Field B] [Algebra K B] [Algebra B W.FunctionField]
    [IsScalarTower K B W.FunctionField]
    (L : IntermediateField B W.FunctionField) (hx : affineX W ∈ L) (hy : affineY W ∈ L) :
    L = ⊤ := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have hc (a : K) : algebraMap K W.FunctionField a ∈ L := by
    rw [IsScalarTower.algebraMap_apply K B W.FunctionField]
    exact L.algebraMap_mem _
  have hp (q : K[X]) : φ (CoordinateRing.mk W (C q)) ∈ L := by
    induction q using Polynomial.induction_on' with
    | add q r ih jh => simp only [map_add]; exact L.add_mem ih jh
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul,map_pow]
      change algebraMap K W.FunctionField c * (affineX W)^n ∈ L
      exact L.mul_mem (hc c) (L.pow_mem hx n)
  have hr (u : W.CoordinateRing) : φ u ∈ L := by
    obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq u
    simp only [CoordinateRing.smul,map_add,mul_one,map_mul]
    exact L.add_mem (hp p) (L.mul_mem (hp q) hy)
  apply top_unique
  intro z _
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective W.CoordinateRing z
  exact L.div_mem (hr a) (hr b)

private def cubic (R : Type*) [Field R] (A B u v : R) : R[X] :=
  X^3 - (C u*X+C v)^2 + C A*X+C B

private theorem degree_cubic (R : Type*) [Field R] (A B u v : R) :
    (cubic R A B u v).degree = 3 := by
  let low : R[X] := -(C u*X+C v)^2 + (C A*X+C B)
  have h : low.degree ≤ 2 := by
    apply (degree_add_le ..).trans (max_le ?_ ?_)
    · rw [degree_neg,degree_pow]; exact (nsmul_le_nsmul_right degree_linear_le 2).trans (by decide)
    · exact degree_linear_le.trans (by decide)
  have he : cubic R A B u v = X^3 + low := by unfold cubic low; ring
  rw [he,degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow 3
  · rw [degree_X_pow]; exact h.trans_lt (by decide)

theorem separator_degree_upper (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {s t : K} (hne : separator W s t ≠ 0) :
    let L := IntermediateField.adjoin K {separator W s t}
    Module.Finite L W.FunctionField ∧ Module.finrank L W.FunctionField ≤ 3 := by
  let F := separator W s t
  let L := IntermediateField.adjoin K {F}
  let x := affineX W
  let y := affineY W
  let κ := algebraMap K L
  let F₀ : L := ⟨F,IntermediateField.mem_adjoin_simple_self K F⟩
  let M := IntermediateField.adjoin L {x}
  have hx : x ∈ M := IntermediateField.mem_adjoin_simple_self L x
  have hF : F ∈ M := M.algebraMap_mem F₀
  have he : F*y = algebraMap K W.FunctionField s*x + algebraMap K W.FunctionField t :=
    separator_times_ordinate W s t
  have hy : y = (algebraMap K W.FunctionField s*x + algebraMap K W.FunctionField t)/F :=
    (eq_div_iff hne).mpr (by rw [mul_comm]; exact he)
  have hgen : M = ⊤ := affine_mem W L M hx (by
    change y ∈ M
    rw [hy]
    exact M.div_mem (M.add_mem (M.mul_mem (M.algebraMap_mem (κ s)) hx) (M.algebraMap_mem (κ t))) hF)
  let p := cubic L (κ W.a₄) (κ W.a₆) (κ s/F₀) (κ t/F₀)
  have hdeg : p.degree = 3 := degree_cubic ..
  have hp0 : p ≠ 0 := by intro h; rw [h,degree_zero] at hdeg; exact (by contradiction)
  have hp : aeval x p=0 := by
    simp only [p,cubic,map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,map_div₀]
    change x^3-(algebraMap K W.FunctionField s / F*x +
      algebraMap K W.FunctionField t / F)^2+
      algebraMap K W.FunctionField W.a₄*x+algebraMap K W.FunctionField W.a₆=0
    have ey : algebraMap K W.FunctionField s/F*x + algebraMap K W.FunctionField t/F = y := by
      rw [hy]; ring
    rw [ey]
    linear_combination -(xy_equation W h₁ h₂ h₃)
  have hi : IsIntegral L x := isAlgebraic_iff_isIntegral.mp ⟨p,hp0,hp⟩
  have hmin : (minpoly L x).natDegree ≤ 3 :=
    natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero L x hp0 hp).trans hdeg.le)
  have hr : Module.finrank L W.FunctionField = (minpoly L x).natDegree := by
    rw [←IntermediateField.finrank_top', ←hgen,IntermediateField.adjoin.finrank hi]
  exact ⟨Module.finite_of_finrank_pos (hr ▸ minpoly.natDegree_pos hi),hr ▸ hmin⟩

end OrbitSeven.FreePole
