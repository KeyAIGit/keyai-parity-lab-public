import KeyaiFormal.OrbitSeven.EqualSumMinimum
import KeyaiFormal.OrbitSeven.FreePoleUpper

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.SingularCounterexample
open FreePole

def cusp : Affine ℚ := ⟨0,0,0,0,0⟩

private theorem plus_nonsingular : cusp.Nonsingular 1 1 := by
  norm_num [Affine.nonsingular_iff,Affine.equation_iff,cusp]

private theorem minus_nonsingular : cusp.Nonsingular 1 (-1) := by
  norm_num [Affine.nonsingular_iff,Affine.equation_iff,cusp]

def posPoint : cusp.Point := .some 1 1 plus_nonsingular
def negPoint : cusp.Point := .some 1 (-1) minus_nonsingular
def parameter : cusp.FunctionField := affineY cusp / affineX cusp

/-- The rational cuspidal cubic has a degree-one function separating two
unequal singleton sums. This rules out dropping smoothness in a converse
from *field degree alone* to equal group sums. -/
theorem cusp_singletons :
    posPoint ≠ negPoint ∧ HasFiniteValue cusp parameter 1 posPoint ∧
    HasFiniteValue cusp parameter (-1) negPoint ∧
    Module.rank (IntermediateField.adjoin ℚ {parameter}) cusp.FunctionField = 1 := by
  have evx {x y : ℚ} (p : cusp.Equation x y) :
      evalPoint cusp p (CoordinateRing.mk cusp (C X)) = x := by
    rw [evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]
  have evy {x y : ℚ} (p : cusp.Equation x y) :
      evalPoint cusp p (CoordinateRing.mk cusp Y) = y := by
    rw [evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]
  refine ⟨?_,ratio_value cusp 1 _ _ (p:=plus_nonsingular) (by rw [evy,evx,mul_one])
    (by rw [evx]; exact one_ne_zero),
    ratio_value cusp (-1) _ _ (p:=minus_nonsingular) (by rw [evy,evx,mul_one])
    (by rw [evx]; exact one_ne_zero),?_⟩
  · intro e
    have he := (Point.some.inj e).2
    norm_num at he
  · let L := IntermediateField.adjoin ℚ {parameter}
    let x := affineX cusp
    let y := affineY cusp
    have h : y^2=x^3 := by
      simpa only [show cusp.a₄=0 from rfl,show cusp.a₆=0 from rfl,map_zero,zero_mul,add_zero]
        using xy_equation cusp rfl rfl rfl
    have xn : x≠0 := by
      intro hx
      rw [hx,zero_pow (by decide : 3≠0)] at h
      exact (pow_ne_zero 2 (Y_ne_zero cusp)) h
    have ht : parameter^2=x := by
      change (y/x)^2=x
      rw [div_pow,h]
      field_simp
    have hx : x∈L := by
      exact (congrArg (fun z : cusp.FunctionField => z ∈ L) ht).mp
        (L.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ parameter) 2)
    have hy : y∈L := by
      have hp := L.mul_mem (IntermediateField.mem_adjoin_simple_self ℚ parameter) hx
      have pr : parameter*x=y := div_mul_cancel₀ _ xn
      rwa [pr] at hp
    change Module.rank L cusp.FunctionField = _
    rw [affine_mem cusp ℚ L hx hy,IntermediateField.rank_top]

end OrbitSeven.SingularCounterexample
