import KeyaiFormal.OrbitSeven.EqualSumNecessity
import KeyaiFormal.OrbitSeven.CanonicalExactLower
import KeyaiFormal.OrbitSeven.FullParityObstruction

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- Equality of the full affine zero ideals of F−1 and −F−1, including
one possibly repeated residual rational point T on the second side,
forces the exact equality of elliptic group sums. -/
theorem sums_eq_of_one_extra_ideal {m : ℕ} (h2 : (2:K)≠0)
    (a b : Fin m → W.Point) (T : W.Point) (F : W.FunctionField)
    (hp : F≠1) (hn : -F≠1)
    (ea : denominatorIdeal W (F-1)⁻¹ = ∏ i,pointIntegralIdeal W (a i))
    (eb : denominatorIdeal W (-F-1)⁻¹ = pointIntegralIdeal W T * ∏ i,pointIntegralIdeal W (b i)) :
    ∑ i,a i = T+∑ i,b i := by
  let extb := Fin.cons (α:=fun _ => W.Point) T b
  have pb : (∏ j,pointIntegralIdeal W (extb j)) = pointIntegralIdeal W T * ∏ i,pointIntegralIdeal W (b i) :=
    Fin.prod_univ_succ _
  let f := Units.mk0 ((F-1)/(-F-1)) (div_ne_zero (sub_ne_zero.mpr hp) (sub_ne_zero.mpr hn))
  have ne₂ : (-2:K)≠0 := neg_ne_zero.mpr h2
  have num : denominatorIdeal W (f:W.FunctionField)⁻¹ = ∏ i,pointIntegralIdeal W (a i) := by
    have e : (f:W.FunctionField)⁻¹ = algebraMap K _ (-1) + algebraMap K _ (-2)*(F-1)⁻¹ := by
      change ((F-1)/(-F-1))⁻¹=_
      simp only [inv_div,map_neg,map_one,map_ofNat]
      field_simp [sub_ne_zero.mpr hp]
      ring
    rw [e,denominator_rescale W _ _ _ ne₂,ea]
  have den : denominatorIdeal W (f:W.FunctionField) = ∏ j,pointIntegralIdeal W (extb j) := by
    have e : (f:W.FunctionField) = algebraMap K _ (-1) + algebraMap K _ (-2)*(-F-1)⁻¹ := by
      change (F-1)/(-F-1)=_
      simp only [map_neg,map_one,map_ofNat]
      field_simp [sub_ne_zero.mpr hn]
      ring
    rw [e,denominator_rescale W _ _ _ ne₂,eb,pb]
  have e := inverse_denominator_principal W f
  rw [den,num] at e
  have sum := (principal_ratio_iff_sum_eq W Finset.univ Finset.univ a extb).mp (by
    refine ⟨f,Units.ext ?_⟩
    rw [Units.val_mul,product_coe,product_coe,coe_toPrincipalIdeal,mul_comm]
    exact e.symm)
  exact sum.trans (Fin.sum_univ_succ _)

/-- At an affine point with F=+1 the inverse of −F−1 is regular, since
its denominator has value −2. Its denominator ideal avoids this point. -/
theorem negative_fibre_ideal_avoids_positive (h2 : (2:K)≠0) {F : W.FunctionField}
    {P : W.Point} (hp : HasFiniteValue W F 1 P) :
    ¬ denominatorIdeal W (-F-1)⁻¹ ≤ pointIntegralIdeal W P := by
  cases P with
  | zero => exact hp.elim
  | some x y h =>
    obtain ⟨a,b,bn,e,v⟩ := hp
    let φ := algebraMap W.CoordinateRing W.FunctionField
    change φ a=F*φ b at e
    have val : evalPoint W h.1 a=evalPoint W h.1 b := by simpa only [one_mul] using v
    have vv : evalPoint W h.1 (-a-b)≠0 := by
      rw [map_sub,map_neg,val]
      intro k
      exact (mul_ne_zero h2 bn) (by linear_combination -k)
    have eq : φ (-a-b) = (-F-1)*φ b := by
      rw [map_sub,map_neg,e]; ring
    have fn : -F-1≠0 := by
      intro z
      have ez := IsFractionRing.injective W.CoordinateRing W.FunctionField
        (eq.trans ((congrArg (·*φ b) z).trans ((zero_mul _).trans (map_zero φ).symm)))
      exact vv (ez ▸ map_zero _)
    intro le
    have mem : -a-b ∈ denominatorIdeal W (-F-1)⁻¹ := by
      refine ⟨b,?_⟩
      change φ b=φ (-a-b)*(-F-1)⁻¹
      rw [eq]; field_simp
    have no := le mem
    rw [←eval_kernel_eq_pointIdeal W h,RingHom.mem_ker] at no
    exact vv no

/-- If both exact affine zero ideals have the prescribed sizes and residual
shape, the full even-m parity assignment is impossible. -/
theorem no_even_residual_ideals (h2 : (2:K)≠0) (m : ℕ) (hm : 0<m) (heven : m%2=0)
    (G T : W.Point) (F : W.FunctionField) (hp : F≠1) (hn : -F≠1)
    (v : ∀ i : Fin m, HasFiniteValue W F 1 (PuncturedParity.evenPoint G i))
    (ea : denominatorIdeal W (F-1)⁻¹ = ∏ i : Fin m,pointIntegralIdeal W (PuncturedParity.evenPoint G i))
    (eb : denominatorIdeal W (-F-1)⁻¹ = pointIntegralIdeal W T *
      ∏ i : Fin m,pointIntegralIdeal W (PuncturedParity.oddPoint G i)) : False := by
  have s := sums_eq_of_one_extra_ideal W h2 _ _ T F hp hn ea eb
  have t := PuncturedParity.full_residual_forced G (by simpa only [zero_add] using s)
  obtain ⟨j,ej⟩ := PuncturedParity.forced_residual_in_even G hm heven
  have vt : HasFiniteValue W F 1 T := (ej.trans t.symm) ▸ v j
  exact negative_fibre_ideal_avoids_positive W h2 vt (eb ▸ Ideal.mul_le_right)

end OrbitSeven.PrescribedDivisors
