import KeyaiFormal.OrbitSeven.EqualSumRank
import KeyaiFormal.OrbitSeven.WeightedDivisors
import KeyaiFormal.OrbitSeven.NormalPolarBound
import KeyaiFormal.OrbitSeven.EqualSumWitness

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] (W : Affine K)

abbrev polarLength (F : W.FunctionField) := Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F)

private theorem den_square_le (F : W.FunctionField) :
    (denominatorIdeal W F)^2 ≤ denominatorIdeal W (F^2) := by
  rw [pow_two,Ideal.mul_le]
  rintro x ⟨u,hu⟩ y ⟨v,hv⟩
  refine ⟨u*v,?_⟩
  let φ := algebraMap W.CoordinateRing W.FunctionField
  change φ u=φ x*F at hu
  change φ v=φ y*F at hv
  change φ (u*v)=φ (x*y)*F^2
  rw [map_mul,map_mul,hu,hv]
  ring

/-- The norm-degree difference doubles on squaring, even if a and b are
an unrelated presentation of the square with arbitrary common base points. -/
private theorem square_degrees {a b u v : W.CoordinateRing} (ha:a≠0) (hb:b≠0) (hu:u≠0) (hv:v≠0)
    (eq : algebraMap _ W.FunctionField a / algebraMap _ W.FunctionField b =
      (algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v)^2) :
    (Algebra.norm K[X] a).natDegree+2*(Algebra.norm K[X] v).natDegree =
       2*(Algebra.norm K[X] u).natDegree+(Algebra.norm K[X] b).natDegree := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  letI := Module.Free.of_basis (CoordinateRing.basis W)
  letI := Module.Finite.of_basis (CoordinateRing.basis W)
  have nm {z : W.CoordinateRing} (h : z≠0) : Algebra.norm K[X] z ≠ 0 := Algebra.norm_ne_zero_iff.mpr h
  have nz {z : W.CoordinateRing} (h : z≠0) : φ z ≠ 0 :=
    fun e => h (IsFractionRing.injective _ W.FunctionField (e.trans (map_zero φ).symm))
  have eq' : a*v^2=u^2*b := IsFractionRing.injective _ W.FunctionField (by
    change φ (a*v^2)=φ (u^2*b)
    simp only [map_mul,map_pow]
    change φ a/φ b=(φ u/φ v)^2 at eq
    rw [div_pow] at eq
    exact (div_eq_div_iff (nz hb) (pow_ne_zero _ (nz hv))).mp eq)
  have deg := congrArg (fun z : W.CoordinateRing => (Algebra.norm K[X] z).natDegree) eq'
  simp only [map_mul,map_pow,natDegree_mul (nm ha) (pow_ne_zero _ (nm hv)),
    natDegree_mul (pow_ne_zero _ (nm hu)) (nm hb),natDegree_pow] at deg
  omega

/-- For two possibly unequal affine colengths, their maximum bounds field
degree when the square of the denominator has at most double colength. -/
theorem rank_le_max_affine_lengths [CharZero K]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (F : W.FunctionField)
    (hT : Transcendental K F) [Module.Finite K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2)]
    (h : Module.finrank K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2) ≤ 2*polarLength W F) :
    Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤
      ((max (polarLength W F) (polarLength W F⁻¹) : ℕ): Cardinal) := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let n := polarLength W F
  let k := polarLength W F⁻¹
  obtain ⟨u,v,vs,frac⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  have hv := mem_nonZeroDivisors_iff_ne_zero.mp vs
  have fz : F≠0 := fun e => hT (e ▸ isAlgebraic_zero)
  have hu : u≠0 := by rintro rfl; rw [map_zero,zero_div] at frac; exact fz frac.symm
  have fr : φ v/φ u=F⁻¹ := by rw [←frac,inv_div]
  have uv := length_denominator_add_base W u v hv
  have vu := length_denominator_add_base W v u hu
  rw [frac] at uv
  rw [fr,sup_comm (Ideal.span {v})] at vu
  change n + _ = _ at uv
  change k + _ = _ at vu
  obtain ⟨b,hm,hb,db⟩ := small_ideal_section W _ n h
  obtain ⟨a,ae⟩ := den_square_le W F hm
  change φ a=φ b*F^2 at ae
  have bn : φ b≠0 := fun e => hb (IsFractionRing.injective _ W.FunctionField (e.trans (map_zero φ).symm))
  have ha : a≠0 := fun eq => (mul_ne_zero bn (pow_ne_zero _ fz)) (ae.symm.trans (eq ▸ map_zero φ))
  have eq : φ a/φ b=F^2 := (div_eq_iff bn).mpr (ae.trans (mul_comm ..))
  have ab := square_degrees W ha hb hu hv (eq.trans (congrArg (·^2) frac.symm))
  change _ ≤ ((max n k:ℕ):Cardinal)
  apply SquareDescent.rank_le_of_square_bound hT
  rw [←eq]
  apply PoleGrowth.rank_ratio_le W h₁ h₂ h₃ hb
  · omega
  · omega
  · exact eq.symm ▸ hT.pow (by decide : 0<2)

/-- Any split affine polar divisor (arbitrary positive orders at rational
affine points) satisfies the square-colength hypothesis. -/
theorem weighted_rank_bound [DecidableEq K] [CharZero K]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (F : W.FunctionField)
    (ht : Transcendental K F) {ι : Type*} [Fintype ι] (b : ι → W.Point)
    (bi : Function.Injective b) (bz : ∀ i,b i≠0) (w : ι → ℕ)
    (hf : denominatorIdeal W F = ∏ i,(pointIntegralIdeal W (b i))^(w i)) :
    Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤
      ((max (polarLength W F) (polarLength W F⁻¹) : ℕ): Cardinal) := by
  have sq : (denominatorIdeal W F)^2=∏ i,(pointIntegralIdeal W (b i))^(2*w i) := by
    rw [hf,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [←pow_mul,Nat.mul_comm]
  have h := PointJets.weighted_point_length W b bi bz (fun i => 2*w i)
  rw [←sq] at h
  letI := h.1
  apply rank_le_max_affine_lengths W h₁ h₂ h₃ F ht
  rw [h.2,polarLength,hf,(PointJets.weighted_point_length W b bi bz w).2,Finset.mul_sum]

end OrbitSeven.PrescribedDivisors
