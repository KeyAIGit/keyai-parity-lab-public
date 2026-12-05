import KeyaiFormal.OrbitSeven.EqualSumQuotient
import KeyaiFormal.OrbitSeven.RelativeIdeals

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole InfinityChart
open scoped OrbitSeven.InfinityChart
variable {K : Type*} [Field K] (W : Affine K)

/-- The denominator ideal is invariant under an affine change of value with unit slope. -/
theorem denominator_rescale (F : W.FunctionField) (u c : K) (hc : c ≠ 0) :
    denominatorIdeal W (algebraMap K _ u + algebraMap K _ c * F) = denominatorIdeal W F := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let ι := algebraMap K W.CoordinateRing
  let ψ := algebraMap K W.FunctionField
  have hι (k : K) : φ (ι k) = ψ k := IsScalarTower.algebraMap_apply K _ _ k |>.symm
  have nc : ψ c ≠ 0 := (map_ne_zero ψ).mpr hc
  ext x
  change (∃ y, φ y=φ x*(ψ u+ψ c*F)) ↔ ∃ y, φ y=φ x*F
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨ι c⁻¹ * (y-ι u*x),?_⟩
    rw [map_mul,map_sub,map_mul,hι,hι,map_inv₀,hy]
    field_simp
    ring
  · rintro ⟨y,hy⟩
    refine ⟨ι u*x+ι c*y,?_⟩
    rw [map_add,map_mul,map_mul,hι,hι,hy]
    ring

/-- Multiplication by a nonzero fraction identifies its two denominator ideals. -/
theorem inverse_denominator_principal (F : W.FunctionFieldˣ) :
    (denominatorIdeal W (F:W.FunctionField)⁻¹ : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)
      = FractionalIdeal.spanSingleton W.CoordinateRing⁰ (F:W.FunctionField) *
        (denominatorIdeal W (F:W.FunctionField) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  apply FractionalIdeal.eq_spanSingleton_mul.mpr
  constructor
  · intro z hz
    obtain ⟨x,⟨y,hy⟩,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    change φ y=φ x*(F:W.FunctionField)⁻¹ at hy
    have he : (F:W.FunctionField)*φ y = φ x := by rw [hy]; field_simp
    exact ⟨φ y,FractionalIdeal.mem_coeIdeal_of_mem _ ⟨x,by simpa [mul_comm] using he.symm⟩,he⟩
  · intro z hz
    obtain ⟨x,⟨y,hy⟩,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz
    change φ y=φ x*(F:W.FunctionField) at hy
    have he : (F:W.FunctionField)*φ x = φ y := by rw [hy,mul_comm]
    change (F:W.FunctionField)*φ x ∈ _
    rw [he]
    refine FractionalIdeal.mem_coeIdeal_of_mem _ ⟨x,?_⟩
    change φ x=φ y*(F:W.FunctionField)⁻¹
    rw [hy,mul_assoc,mul_inv_cancel₀ F.ne_zero,mul_one]

variable [DecidableEq K] [CharZero K]
omit [CharZero K] in
private theorem negative_value {F : W.FunctionField} {v : K} {Q : W.Point}
    (h : HasFiniteValue W F v Q) : HasFiniteValue W (-F) (-v) Q := by
  cases Q with
  | zero => exact h.elim
  | some x y p =>
    obtain ⟨a,b,hb,he,hv⟩ := h
    exact ⟨-a,b,hb,by rw [map_neg,he,neg_mul],by rw [map_neg,hv,neg_mul]⟩

omit [DecidableEq K] [CharZero K] in
private theorem negative_reg {F : W.FunctionField} {m : ℕ} {h₁ : W.a₁=0} {h₂ : W.a₂=0}
    {h₃ : W.a₃=0} (r : RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F m) :
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ (-F) m := by
  have hd := denominator_rescale W F 0 (-1) (by norm_num)
  simp only [map_zero,map_neg,map_one,neg_one_mul,zero_add] at hd
  obtain ⟨hr,g,a,b,hb,hu,he,hg⟩ := r
  exact ⟨hd ▸ hr,-g,-a,b,hb,hu,by rw [map_neg,he,neg_mul],by
    have hmap := map_neg (incl W.a₄ W.a₆) g
    rw [hmap,map_neg,neg_mul,hg]⟩

private theorem ne_one_of_minus_value {F : W.FunctionField} {Q : W.Point}
    (v : HasFiniteValue W F (-1) Q) : F≠1 := by
  rintro rfl
  cases Q with
  | zero => exact v.elim
  | some x y p =>
    rw [← map_one (algebraMap K W.FunctionField)] at v
    have e := finite_value_unique W v (at_const W p (1:K))
    norm_num at e

/-- Sharp affine polar length, together with extension at infinity, forces equality
of the two group sums. All point ideals have been counted with multiplicity. -/
theorem sums_eq_of_sharp_polar_length {ι : Type*} [Fintype ι] [Nonempty ι]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (a b : ι → W.Point) (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (F : W.FunctionField)
    (r : RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F (Fintype.card ι))
    (hv : BalancedFibres.Prescribes W a b F) : ∑ i, a i = ∑ i, b i := by
  classical
  let i := Classical.choice (inferInstance : Nonempty ι)
  have hp : F≠1 := ne_one_of_minus_value W (hv.2 i)
  have hn : -F≠1 := ne_one_of_minus_value W (negative_value W (hv.1 i))
  have vn (j : ι) : HasFiniteValue W (-F) 1 (b j) := by
    simpa only [neg_neg] using negative_value W (hv.2 j)
  have A := (free_length_lower_with_equality W h₁ h₂ h₃ a ai az F _ r hp hv.1).2 rfl
  have B := (free_length_lower_with_equality W h₁ h₂ h₃ b bi bz (-F) _ (negative_reg W r) hn vn).2 rfl
  have np : F-1≠0 := sub_ne_zero.mpr hp
  have nn : -F-1≠0 := sub_ne_zero.mpr hn
  let T : W.FunctionFieldˣ := Units.mk0 ((F-1)/(-F-1)) (div_ne_zero np nn)
  have hd : denominatorIdeal W (T:W.FunctionField) = ∏ j,pointIntegralIdeal W (b j) := by
    have eq : (T:W.FunctionField) = algebraMap K _ (-1) + algebraMap K _ (-2)*(-F-1)⁻¹ := by
      change (F-1)/(-F-1) = _
      simp only [map_neg,map_one,map_ofNat]
      field_simp
      ring
    rw [eq,denominator_rescale W _ (-1) (-2) (by norm_num),B]
  have hz : denominatorIdeal W (T:W.FunctionField)⁻¹ = ∏ j,pointIntegralIdeal W (a j) := by
    have eq : (T:W.FunctionField)⁻¹ = algebraMap K _ (-1) + algebraMap K _ (-2)*(F-1)⁻¹ := by
      change ((F-1)/(-F-1))⁻¹ = _
      simp only [inv_div,map_neg,map_one,map_ofNat]
      field_simp
      ring
    rw [eq,denominator_rescale W _ (-1) (-2) (by norm_num),A]
  have frac := inverse_denominator_principal W T
  rw [hd,hz] at frac
  apply (principal_ratio_iff_sum_eq W Finset.univ Finset.univ a b).mp
  refine ⟨T, Units.ext ?_⟩
  rw [Units.val_mul, product_coe,product_coe,coe_toPrincipalIdeal,mul_comm]
  exact frac.symm


end OrbitSeven.PrescribedDivisors
