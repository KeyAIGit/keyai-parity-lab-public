import KeyaiFormal.OrbitSeven.CosetMobius
import KeyaiFormal.OrbitSeven.FreeFibreLower

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Polynomial.Bivariate
namespace OrbitSeven
open FreePole

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

omit [CharZero K] in
/-- A fraction with finite value one forces the numerator and denominator of
    every presentation to agree at the point, including a common base point. -/
private theorem eval_sub_eq_zero {x y : K} (p : W.Nonsingular x y) (a b : W.CoordinateRing)
    (hb : b≠0) (hv : HasFiniteValue W (algebraMap _ _ a / algebraMap _ _ b) 1 (.some x y p)) :
    evalPoint W p.1 (a-b)=0 := by
  obtain ⟨v,w,hw,eq,ev⟩ := hv
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have hn : φ b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb
  have e : a*w=v*b := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
    change φ (a*w) = φ (v*b)
    change φ v = φ a / φ b * φ w at eq
    rw [map_mul,map_mul,eq]
    field_simp)
  have ee := congrArg (evalPoint W p.1) e
  simp only [map_mul] at ee
  rw [one_mul] at ev
  rw [ev,mul_comm (evalPoint W p.1 w)] at ee
  rw [map_sub,sub_eq_zero]
  exact mul_right_cancel₀ hw ee

include h₁ h₂ h₃ in
/-- A fibre with m distinct rational points forces every coordinate-ring
    fraction a/b for a nonconstant function to have maximal norm degree at least m. -/
theorem fibre_le_presentation_degree {ι : Type*} [Fintype ι] (p : ι → W.Point)
    (hi : Function.Injective p) (hn : ∀ i, p i ≠ 0) (a b : W.CoordinateRing)
    (hb : b ≠ 0) (hab : a ≠ b)
    (vals : ∀ i, HasFiniteValue W (algebraMap _ _ a / algebraMap _ _ b) 1 (p i)) :
    Fintype.card ι ≤ max (Algebra.norm K[X] a).natDegree (Algebra.norm K[X] b).natDegree := by
  classical
  let s := a-b
  let I := Ideal.span ({s} : Set W.CoordinateRing)
  let J := ∏ i, pointIntegralIdeal W (p i)
  have hs : s ≠ 0 := sub_ne_zero.mpr hab
  have hp (i : ι) : s ∈ pointIntegralIdeal W (p i) := by
    cases eq : p i with
    | zero => exact (hn i eq).elim
    | some x y pf =>
      rw [← eval_kernel_eq_pointIdeal W pf]
      exact eval_sub_eq_zero W pf a b hb (eq ▸ vals i)
  have hij : I ≤ J := by
    have pair : Pairwise (Function.onFun IsCoprime (fun i => pointIntegralIdeal W (p i))) := by
      intro i j h
      haveI := point_maximal W _ (hn i)
      haveI := point_maximal W _ (hn j)
      exact Ideal.isCoprime_of_isMaximal (fun he => h (hi (integrals_inj W he)))
    dsimp only [I,J]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ h => pair h)]
    exact le_iInf fun i => le_iInf fun _ => (Ideal.span_singleton_le_iff_mem _).mpr (hp i)
  haveI : Module.Finite K (W.CoordinateRing ⧸ I) := by
    let basis := CoordinateRing.basis W
    have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hs
    let e := (I.quotientEquivPiSpan basis hi).restrictScalars K
    haveI (i : Fin 2) : Module.Finite K (K[X] ⧸ Ideal.span {I.smithCoeffs basis hi i}) :=
      (AdjoinRoot.powerBasis (I.smithCoeffs_ne_zero basis hi i)).finite
    exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hm := LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.factorₐ K hij).toLinearMap)
    (Ideal.Quotient.factor_surjective hij)
  have hj : Module.finrank K (W.CoordinateRing ⧸ J) = Fintype.card ι :=
    (quotientProductEquiv W p hi hn).toLinearEquiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)
  have hI : Module.finrank K (W.CoordinateRing ⧸ I) = (Algebra.norm K[X] s).natDegree :=
    finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hs
  rw [hj,hI] at hm
  apply hm.trans
  dsimp only [s]
  rw [sub_eq_add_neg]
  exact natDegree_add_le W h₁ h₂ h₃ _ _ _ (le_max_left _ _) (by rw [norm_degree_neg]; exact le_max_right _ _)

end OrbitSeven
