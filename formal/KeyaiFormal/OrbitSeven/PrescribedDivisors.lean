import KeyaiFormal.OrbitSeven.BalancedFibres
import KeyaiFormal.OrbitSeven.DenominatorLength

/-! Prescribed affine divisors with an arbitrary common group sum. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- Equality of the two group sums is both necessary and sufficient for
the *exact* quotient of the two products of point ideals to be principal.
Repetitions encode multiplicity, and the neutral point contributes the unit ideal. -/
theorem principal_ratio_iff_sum_eq {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (a : ι → W.Point) (b : κ → W.Point) :
    (∃ f : W.FunctionFieldˣ, (∏ j ∈ J,pointIdeal W (b j)) *
      toPrincipalIdeal W.CoordinateRing W.FunctionField f = ∏ i ∈ I,pointIdeal W (a i)) ↔
    ∑ i ∈ I,a i = ∑ j ∈ J,b j := by
  constructor
  · intro h
    have e := ClassGroup.mk_eq_mk.mpr h
    rw [class_product,class_product] at e
    exact Point.toClass_injective (Additive.toMul.injective e.symm)
  · exact principal_ratio_of_sum_eq W I J a b

theorem avoid_product {ι : Type*} [Fintype ι]
    (P : W.Point) (b : ι → W.Point) (hP : P≠0) (hb : ∀ i,b i≠0) (hdis : P ∉ Set.range b) :
    ¬(∏ i,pointIntegralIdeal W (b i)) ≤ pointIntegralIdeal W P := by
  classical
  have hm := point_maximal W P hP
  intro h
  obtain ⟨j,_,hend⟩ := hm.isPrime.prod_le.mp h
  exact hdis ⟨j,integrals_inj W ((point_maximal W _ (hb j)).eq_of_le hm.ne_top hend)⟩

omit [DecidableEq K] in
theorem product_le_factor {ι : Type*} [Fintype ι] (a : ι → W.Point) (i : ι) :
    (∏ j,pointIntegralIdeal W (a j)) ≤ pointIntegralIdeal W (a i) :=
  Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))

/-- A function with a pole at Q cannot have value zero there. A function with
denominator ideal avoiding Q and inverse denominator ideal vanishing on Q has
finite value zero. This criterion works with nonprincipal denominator ideals. -/
theorem zero_of_denominator_ideals {Q : W.Point} (hQ : Q≠0)
    (F : W.FunctionField) (hF : F≠0)
    (hreg : ¬denominatorIdeal W F ≤ pointIntegralIdeal W Q)
    (hzero : denominatorIdeal W F⁻¹ ≤ pointIntegralIdeal W Q) : HasFiniteValue W F 0 Q := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y p =>
    rw [←eval_kernel_eq_pointIdeal W p] at hzero hreg
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp hreg
    obtain ⟨a,e⟩ := hb
    let φ := algebraMap W.CoordinateRing W.FunctionField
    change φ a=φ b*F at e
    have ha : a ∈ denominatorIdeal W F⁻¹ :=
      ⟨b,by change φ b=φ a*F⁻¹; rw [e,mul_assoc,mul_inv_cancel₀ hF,mul_one]⟩
    exact ⟨a,b,nb,e.trans (mul_comm ..),by rw [zero_mul]; exact hzero ha⟩

private theorem mobius_at_zero {x y : K} {p : W.Nonsingular x y} {F : W.FunctionField}
    (h : At W p F 0) : At W p ((1-F)/(1+F)) 1 := by
  obtain ⟨a,b,hn,he,ez⟩ := h
  let φ := algebraMap W.CoordinateRing W.FunctionField
  change φ a=F*φ b at he
  have hv : evalPoint W p.1 a=0 := by simpa only [zero_mul] using ez
  have hden : evalPoint W p.1 (b+a) ≠ 0 := by rw [map_add,hv,add_zero]; exact hn
  have hnf : 1+F≠0 := by
    intro e
    have k : φ (b+a) = 0 := by rw [map_add,he]; linear_combination φ b*e
    exact hden ((IsFractionRing.injective _ W.FunctionField (k.trans (map_zero φ).symm)) ▸ map_zero _)
  refine ⟨b-a,b+a,hden,?_,?_⟩
  · change φ (b-a) = (1-F)/(1+F)*φ (b+a)
    rw [map_sub,map_add,he]; field_simp
  · rw [map_sub,map_add,hv,sub_zero,add_zero,one_mul]

private theorem mobius_at_pole {x y : K} {p : W.Nonsingular x y} {F : W.FunctionField}
    (hF : F≠0) (h : At W p F⁻¹ 0) : At W p ((1-F)/(1+F)) (-1) := by
  have ha := mobius_at_zero W h
  have hsym : (1-F)/(1+F) = -((1-F⁻¹)/(1+F⁻¹)) := by
    by_cases e : 1+F=0
    · have hv : F = -1 := by linear_combination e
      rw [hv]; norm_num
    · have e' : 1+F⁻¹≠0 := by
        intro k; apply e; field_simp [hF] at k; linear_combination k
      apply (div_eq_iff e).mpr
      rw [neg_mul,div_mul_eq_mul_div]
      have hbis : (1-F) * (1+F⁻¹) = -((1-F⁻¹)*(1+F)) := by field_simp; ring
      rw [←neg_div]
      exact (eq_div_iff e').mpr hbis
  obtain ⟨a,b,hb,he,ev⟩ := ha
  refine ⟨-a,b,hb,?_,?_⟩
  · rw [map_neg,he,hsym,neg_mul]
  · rw [map_neg,ev,one_mul,neg_one_mul]

variable {ι : Type*} [Fintype ι]

/-- Finite values at all prescribed points, from exact numerator and
denominator ideals of the signed quotient. -/
theorem mobius_values (a b : ι → W.Point) (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0)
    (dis : Disjoint (Set.range a) (Set.range b)) (F : W.FunctionField) (hne : F≠0)
    (den : denominatorIdeal W F = ∏ i,pointIntegralIdeal W (b i))
    (num : denominatorIdeal W F⁻¹ = ∏ i,pointIntegralIdeal W (a i)) :
    BalancedFibres.Prescribes W a b ((1-F)/(1+F)) := by
  have half (x y : ι → W.Point) (xz : ∀ i,x i≠0) (yz : ∀ i,y i≠0)
      (hd : Disjoint (Set.range x) (Set.range y)) (f : W.FunctionField) (fn : f≠0)
      (h₁ : denominatorIdeal W f = ∏ i,pointIntegralIdeal W (y i))
      (h₂ : denominatorIdeal W f⁻¹ = ∏ i,pointIntegralIdeal W (x i)) (i : ι) :
      HasFiniteValue W f 0 (x i) := by
    apply zero_of_denominator_ideals W (xz i) f fn
    · rw [h₁]; exact avoid_product W _ _ (xz i) yz (Set.disjoint_left.mp hd (Set.mem_range_self i))
    · rw [h₂]; exact product_le_factor W x i
  constructor <;> intro i
  · have h := half a b az bz dis F hne den num i
    cases e : a i with
    | zero => exact (az i e).elim
    | some _ _ p => rw [e] at h; exact mobius_at_zero W h
  · have h := half b a bz az dis.symm F⁻¹ (inv_ne_zero hne) num (by simpa only [inv_inv] using den) i
    cases e : b i with
    | zero => exact (bz i e).elim
    | some _ _ p => rw [e] at h; exact mobius_at_pole W hne h

end OrbitSeven.PrescribedDivisors
