import KeyaiFormal.OrbitSeven.EqualSumQuotient
import KeyaiFormal.OrbitSeven.SmallIdealSection
import KeyaiFormal.OrbitSeven.SquareDescent

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

omit [DecidableEq K] [CharZero K] in
private theorem den_sq (F : W.FunctionField) :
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

omit [DecidableEq K] [CharZero K] in
private theorem ratio_eq_sq_degree {a b u v : W.CoordinateRing} (ha:a≠0) (hb:b≠0) (hu:u≠0) (hv:v≠0)
    (eq : algebraMap _ W.FunctionField a / algebraMap _ W.FunctionField b =
      (algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v)^2)
    (deq : (Algebra.norm K[X] u).natDegree = (Algebra.norm K[X] v).natDegree) :
    (Algebra.norm K[X] a).natDegree = (Algebra.norm K[X] b).natDegree := by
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

omit [DecidableEq K] in
/-- A balanced presentation and a sharp upper bound on the colength of the
square denominator imply the exact rank upper bound by quadratic descent. -/
theorem rank_of_square_colength (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (F : W.FunctionField) (hT : Transcendental K F) (m : ℕ)
    [Module.Finite K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2)]
    (h : Module.finrank K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2) ≤ 2*m)
    (u v : W.CoordinateRing) (hv : v ≠ 0)
    (he : algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v = F)
    (de : (Algebra.norm K[X] u).natDegree = (Algebra.norm K[X] v).natDegree) :
    Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (m:Cardinal) := by
  obtain ⟨b,hm,hb,db⟩ := small_ideal_section W _ m h
  obtain ⟨a,ae⟩ := den_sq W F hm
  let φ := algebraMap W.CoordinateRing W.FunctionField
  change φ a=φ b*F^2 at ae
  have nz : F≠0 := fun e => hT (e ▸ isAlgebraic_zero)
  have hu : u≠0 := by rintro rfl; rw [map_zero,zero_div] at he; exact nz he.symm
  have bn : φ b≠0 := fun e => hb (IsFractionRing.injective _ W.FunctionField (e.trans (map_zero φ).symm))
  have ha : a≠0 := fun eq => (mul_ne_zero bn (pow_ne_zero _ nz)) (ae.symm.trans (eq ▸ map_zero φ))
  have frac : φ a/φ b=F^2 := (div_eq_iff bn).mpr (ae.trans (mul_comm ..))
  have da := ratio_eq_sq_degree W ha hb hu hv (frac.trans (congrArg (·^2) he.symm)) de
  apply SquareDescent.rank_le_of_square_bound hT
  rw [←frac]
  exact PoleGrowth.rank_ratio_le W h₁ h₂ h₃ hb _ (da.le.trans db) db (frac.symm ▸ hT.pow (by decide : 0<2))

end OrbitSeven.PrescribedDivisors
