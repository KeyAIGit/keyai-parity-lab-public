import KeyaiFormal.OrbitSeven.FractionNormLower
import KeyaiFormal.OrbitSeven.InfinityDegree

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators
namespace OrbitSeven
open FreePole

variable {K : Type*} [Field K] (W : Affine K)

/-- Clearing a denominator identifies the affine denominator ideal by divisibility
    in the affine coordinate ring. No coprimality assumption is required. -/
theorem mem_denominator_ratio {a b x : W.CoordinateRing} (hb : b ≠ 0) :
    x ∈ denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b) ↔ b ∣ a*x := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have inj := IsFractionRing.injective W.CoordinateRing W.FunctionField
  have bn : φ b ≠ 0 := by simpa only [map_zero] using inj.ne hb
  change (∃ z, φ z = φ x * (φ a/φ b)) ↔ _
  constructor
  · rintro ⟨z,he⟩
    refine ⟨z,inj ?_⟩
    change φ (a*x) = φ (b*z)
    rw [map_mul,map_mul,he]
    field_simp
  · rintro ⟨z,he⟩
    refine ⟨z,?_⟩
    have h := congrArg φ he
    simp only [map_mul] at h
    field_simp
    linear_combination -h

private theorem finite_quot_principal {b : W.CoordinateRing} (hb : b ≠ 0) :
    Module.Finite K (W.CoordinateRing ⧸ Ideal.span {b}) := by
  let I := Ideal.span ({b}:Set W.CoordinateRing)
  let basis := CoordinateRing.basis W
  have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hb
  let e := (I.quotientEquivPiSpan basis hi).restrictScalars K
  haveI (i : Fin 2) : Module.Finite K (K[X] ⧸ Ideal.span {I.smithCoeffs basis hi i}) :=
    (AdjoinRoot.powerBasis (I.smithCoeffs_ne_zero basis hi i)).finite
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- Polar length of a fractional presentation plus the common base locus length
    equals the norm degree of its denominator, including repeated factors. -/
theorem length_denominator_add_base (a b : W.CoordinateRing) (hb : b ≠ 0) :
    Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b)) +
    Module.finrank K (W.CoordinateRing ⧸ Ideal.span {a} ⊔ Ideal.span {b}) =
      (Algebra.norm K[X] b).natDegree := by
  let B : Ideal W.CoordinateRing := Ideal.span {b}
  let J : Ideal W.CoordinateRing := Ideal.span {a} ⊔ B
  let D := denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b)
  let α : W.CoordinateRing →ₗ[K] W.CoordinateRing ⧸ B :=
    (Ideal.Quotient.mkₐ K B).toLinearMap.comp (LinearMap.mul K _ a)
  let π : (W.CoordinateRing ⧸ B) →ₗ[K] (W.CoordinateRing ⧸ J) :=
    (Ideal.Quotient.factorₐ K (show B ≤ J from le_sup_right)).toLinearMap
  have hker : LinearMap.ker α = D.restrictScalars K := by
    ext x
    change Ideal.Quotient.mk B (a*x) = 0 ↔ x ∈ D
    rw [Ideal.Quotient.eq_zero_iff_mem,mem_denominator_ratio W hb]
    exact Ideal.mem_span_singleton
  have hex : LinearMap.range α = LinearMap.ker π := by
    ext w
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective w
    change (∃ z, Ideal.Quotient.mk B (a*z) = Ideal.Quotient.mk B w) ↔ Ideal.Quotient.mk J w = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton_sup]
    constructor
    · rintro ⟨z,h⟩
      refine ⟨z,w-a*z,Ideal.Quotient.eq.mp h.symm,by ring⟩
    · rintro ⟨z,t,ht,rfl⟩
      refine ⟨z,?_⟩
      rw [map_add,map_mul,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr ht,add_zero,mul_comm]
  have hfin : Module.Finite K (W.CoordinateRing ⧸ B) := finite_quot_principal W hb
  let e := (Submodule.quotEquivOfEq _ _ hker.symm).trans α.quotKerEquivRange
  have deq : Module.finrank K (W.CoordinateRing ⧸ D) = Module.finrank K (LinearMap.range α) := e.finrank_eq
  have hsur : Function.Surjective π := Ideal.Quotient.factor_surjective (show B ≤ J from le_sup_right)
  have peq := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur,finrank_top,← hex,← deq] at peq
  change Module.finrank K (W.CoordinateRing ⧸ D) + Module.finrank K (W.CoordinateRing ⧸ J) = _
  rw [add_comm,peq]
  exact finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hb

private theorem subtract_one_denominator (F : W.FunctionField) :
    denominatorIdeal W (F-1) = denominatorIdeal W F := by
  ext x
  change (∃ a, algebraMap W.CoordinateRing W.FunctionField a = algebraMap _ _ x * (F-1)) ↔ _
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a+x,?_⟩
    rw [map_add,ha]
    ring
  · rintro ⟨a,ha⟩
    refine ⟨a-x,?_⟩
    rw [map_sub,ha]
    ring

private theorem inverse_denominator_at_value {F : W.FunctionField} (hF : F ≠ 1)
    {x y : K} (p : W.Nonsingular x y) [DecidableEq K] (hv : HasFiniteValue W F 1 (.some _ _ p)) :
    denominatorIdeal W (F-1)⁻¹ ≤ pointIntegralIdeal W (.some _ _ p) := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  rintro t ⟨z,hz⟩
  obtain ⟨a,b,hb,he,hv⟩ := hv
  change φ z = φ t * (F-1)⁻¹ at hz
  change φ a = F*φ b at he
  have hmul : z*(a-b) = t*b := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
    change φ (z*(a-b))=φ (t*b)
    rw [map_mul,map_sub,map_mul,he,← sub_one_mul,hz]
    field_simp [sub_ne_zero.mpr hF])
  have eq := congrArg (evalPoint W p.1) hmul
  simp only [map_mul,map_sub,hv,one_mul,sub_self,mul_zero] at eq
  rw [← eval_kernel_eq_pointIdeal W p,RingHom.mem_ker]
  exact (mul_eq_zero.mp eq.symm).resolve_right hb

private theorem finite_denominator_quot (a b : W.CoordinateRing) (hb : b ≠ 0) :
    Module.Finite K (W.CoordinateRing ⧸ denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b)) := by
  have le : Ideal.span {b} ≤ denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b) :=
    (Ideal.span_singleton_le_iff_mem _).mpr ((mem_denominator_ratio W hb).mpr (dvd_mul_left b a))
  haveI := finite_quot_principal W hb
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ K le).toLinearMap (Ideal.Quotient.factor_surjective le)

open InfinityChart

/-- A regular function at infinity with m distinct marked affine points in its
    one-fibre has at least m poles counted by affine colength, regardless of
    whether its denominator ideal is principal. -/
theorem free_length_lower_with_equality [DecidableEq K] [CharZero K] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι : Type*} [Fintype ι] (p : ι → W.Point) (hi : Function.Injective p)
    (hn : ∀ i, p i ≠ 0) (F : W.FunctionField) (k : ℕ)
    (hreg : RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k) (hne : F ≠ 1)
    (hv : ∀ i, HasFiniteValue W F 1 (p i)) : Fintype.card ι ≤ k ∧
      (Fintype.card ι = k → denominatorIdeal W (F-1)⁻¹ = ∏ i, pointIntegralIdeal W (p i)) := by
  classical
  obtain ⟨hlen,g,a,b,hb,_,hf,eg⟩ := hreg
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let s := a-b
  have bn : φ b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb
  have fr : φ a/φ b=F := (div_eq_iff bn).mpr hf
  have sr : φ s / φ b = F-1 := by dsimp only [s]; rw [map_sub,sub_div,fr,div_self bn]
  have rs : φ b / φ s = (F-1)⁻¹ := by rw [← sr,inv_div]
  have hs : s≠0 := by
    intro h
    rw [h,map_zero,zero_div] at sr
    exact hne (sub_eq_zero.mp sr.symm)
  have nle : (Algebra.norm K[X] s).natDegree ≤ (Algebra.norm K[X] b).natDegree := by
    apply infinity_ratio_degree_le W h₁ h₂ h₃ hb
    refine ⟨g-1,?_⟩
    dsimp only [s]
    rw [map_sub,map_sub,map_one,sub_mul,one_mul,eg]
  have ed := length_denominator_add_base W s b hb
  have ei := length_denominator_add_base W b s hs
  change φ s / φ b = F-1 at sr
  rw [sr,subtract_one_denominator,hlen] at ed
  rw [rs,sup_comm (Ideal.span {b})] at ei
  let D := denominatorIdeal W (F-1)⁻¹
  have hnD : Module.finrank K (W.CoordinateRing ⧸ D) ≤ k := by
    dsimp only [D]
    omega
  haveI : Module.Finite K (W.CoordinateRing ⧸ D) := by
    apply (congrArg (fun H : W.FunctionField =>
      Module.Finite K (W.CoordinateRing ⧸ denominatorIdeal W H)) rs).mp
    exact finite_denominator_quot W b s hs
  let J := ∏ i, pointIntegralIdeal W (p i)
  have hle : D ≤ J := by
    have pair : Pairwise (Function.onFun IsCoprime (fun i => pointIntegralIdeal W (p i))) := by
      intro i j h
      haveI := point_maximal W _ (hn i)
      haveI := point_maximal W _ (hn j)
      exact Ideal.isCoprime_of_isMaximal (fun hh => h (hi (integrals_inj W hh)))
    dsimp only [J]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ h => pair h)]
    apply le_iInf
    intro i
    apply le_iInf
    intro _
    cases hx : p i with
    | zero => exact (hn i hx).elim
    | some x y t => exact inverse_denominator_at_value W hne t (hx ▸ hv i)
  have h := LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ K hle).toLinearMap)
    (Ideal.Quotient.factor_surjective hle)
  have e : Module.finrank K (W.CoordinateRing ⧸ J) = Fintype.card ι :=
    (quotientProductEquiv W p hi hn).toLinearEquiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)
  refine ⟨e ▸ h.trans hnD, ?_⟩
  intro heq
  let f := (Ideal.Quotient.factorₐ K hle).toLinearMap
  haveI : Module.Finite K (W.CoordinateRing ⧸ J) := Module.Finite.of_surjective f
    (Ideal.Quotient.factor_surjective hle)
  have fd : Module.finrank K (W.CoordinateRing ⧸ D) = Module.finrank K (W.CoordinateRing ⧸ J) := by omega
  have hinj : Function.Injective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mpr
    (Ideal.Quotient.factor_surjective hle)
  refine le_antisymm hle ?_
  intro t ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  change Ideal.Quotient.mk J t = _
  rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact ht

theorem free_length_lower [DecidableEq K] [CharZero K] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι : Type*} [Fintype ι] (p : ι → W.Point) (hi : Function.Injective p)
    (hn : ∀ i, p i ≠ 0) (F : W.FunctionField) (k : ℕ)
    (hreg : RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k) (hne : F ≠ 1)
    (hv : ∀ i, HasFiniteValue W F 1 (p i)) : Fintype.card ι ≤ k :=
  (free_length_lower_with_equality W h₁ h₂ h₃ p hi hn F k hreg hne hv).1

end OrbitSeven
