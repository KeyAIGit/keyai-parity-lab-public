import KeyaiFormal.OrbitSeven.AffineCosetSections
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped BigOperators nonZeroDivisors
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

omit [DecidableEq K] in
private theorem finite_nonzero_ideal {I : Ideal W.CoordinateRing} (hi : I ≠ ⊥) :
    Module.Finite K (W.CoordinateRing ⧸ I) := by
  let b := CoordinateRing.basis W
  let e := (I.quotientEquivPiSpan b hi).restrictScalars K
  haveI (i : Fin 2) : Module.Finite K (K[X] ⧸ Ideal.span {I.smithCoeffs b hi i}) :=
    (AdjoinRoot.powerBasis (I.smithCoeffs_ne_zero b hi i)).finite
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

omit [DecidableEq K] in
private theorem norm_XClass (x : K) :
    (Algebra.norm K[X] (CoordinateRing.XClass W x)).natDegree=2 := by
  change (Algebra.norm K[X] (algebraMap K[X] W.CoordinateRing (X-C x))).natDegree=2
  rw [Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W)]
  simp

omit [DecidableEq K] in
private theorem point_square_min (P : W.Point) (hp : P ≠ 0) :
    Module.Finite K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^2) ∧
    2 ≤ Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^2) := by
  let I := pointIntegralIdeal W P
  let J := I^2
  have hu : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y p => rw [show (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
                           (CoordinateRing.XYIdeal' p : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) from
                         (CoordinateRing.XYIdeal'_eq p).symm]; exact Units.isUnit _
  have hn : J ≠ ⊥ := by
    intro h
    have hJ := hu.pow 2
    rw [← FractionalIdeal.coeIdeal_pow,show I^2=⊥ from h,FractionalIdeal.coeIdeal_bot] at hJ
    exact not_isUnit_zero hJ
  haveI := finite_nonzero_ideal W hn
  refine ⟨inferInstance,?_⟩
  have hi : J < I := by
    change I^2 < I
    rw [pow_two]
    apply lt_of_le_of_ne (show I*I ≤ I from Ideal.mul_le_right)
    intro he
    have e : (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) *
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) * 1 := by
      rw [mul_one,← FractionalIdeal.coeIdeal_mul,he]
    have eq := hu.mul_left_cancel e
    apply (point_maximal W P hp).ne_top
    apply (FractionalIdeal.coeIdeal_inj (K:=W.FunctionField)).mp
    rwa [FractionalIdeal.coeIdeal_top]
  let π := (Ideal.Quotient.factorₐ K hi.le).toLinearMap
  have hs : Function.Surjective π := Ideal.Quotient.factor_surjective hi.le
  haveI := Module.Finite.of_surjective π hs
  have dr : Module.finrank K (W.CoordinateRing ⧸ I)=1 :=
    (pointResidueEquiv W P hp).toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  have hne : ¬ Function.Injective π := by
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt hi
    intro h
    apply hx'
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h
    change Ideal.Quotient.mk I x = π 0
    rw [map_zero,Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have hneq : Module.finrank K (W.CoordinateRing ⧸ J) ≠ Module.finrank K (W.CoordinateRing ⧸ I) := by
    intro eq
    exact hne ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hs)
  change 2 ≤ Module.finrank K (W.CoordinateRing ⧸ J)
  omega

omit [DecidableEq K] in
private theorem point_square_length (P : W.Point) (hp : P ≠ 0) :
    Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^2) = 2 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y p =>
    let y' := W.negY x y
    let pn : W.Nonsingular x y' := (W.nonsingular_neg ..).mpr p
    let I := pointIntegralIdeal W (.some _ _ p)
    let J := pointIntegralIdeal W (.some _ _ pn)
    let Xc := CoordinateRing.XClass W x
    have hX : Xc ≠ 0 := CoordinateRing.XClass_ne_zero x
    have hIJ : J*I=Ideal.span {Xc} := CoordinateRing.XYIdeal_neg_mul p
    by_cases eq : I=J
    · change Module.finrank K (W.CoordinateRing ⧸ I^2)=2
      rw [←eq] at hIJ
      rw [pow_two,hIJ,finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hX,norm_XClass]
    · haveI := point_maximal W _ (Point.some_ne_zero p)
      haveI := point_maximal W _ (Point.some_ne_zero pn)
      have hc : IsCoprime I J := Ideal.isCoprime_of_isMaximal eq
      haveI finI := (point_square_min W _ (Point.some_ne_zero p)).1
      haveI finJ := (point_square_min W _ (Point.some_ne_zero pn)).1
      have dI := (point_square_min W _ (Point.some_ne_zero p)).2
      have dJ := (point_square_min W _ (Point.some_ne_zero pn)).2
      change 2 ≤ Module.finrank K (W.CoordinateRing ⧸ I^2) at dI
      change 2 ≤ Module.finrank K (W.CoordinateRing ⧸ J^2) at dJ
      have hm : I^2*J^2 = Ideal.span {Xc^2} := by
        rw [← mul_pow,mul_comm I J,hIJ,pow_two,pow_two,Ideal.span_singleton_mul_span_singleton]
      let ec : (W.CoordinateRing ⧸ I^2*J^2) ≃ₐ[K]
          (W.CoordinateRing ⧸ I^2) × (W.CoordinateRing ⧸ J^2) :=
        AlgEquiv.ofRingEquiv (f:=Ideal.quotientMulEquivQuotientProd _ _ hc.pow) (fun _ => rfl)
      have d := ec.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod,hm,finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) (pow_ne_zero 2 hX),
         map_pow,Polynomial.natDegree_pow,norm_XClass] at d
      change Module.finrank K (W.CoordinateRing ⧸ I^2) = 2
      omega

/-- The first-order neighborhoods of distinct smooth affine rational points
    each have length two, including vertical tangencies. -/
theorem point_squares_length {ι : Type*} [Fintype ι] (a : ι → W.Point)
    (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0) :
    Module.Finite K (W.CoordinateRing ⧸ (∏ i, pointIntegralIdeal W (a i))^2) ∧
    Module.finrank K (W.CoordinateRing ⧸ (∏ i, pointIntegralIdeal W (a i))^2) = 2*Fintype.card ι := by
  classical
  let I := fun i => (pointIntegralIdeal W (a i))^2
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    haveI := point_maximal W (a i) (hn i)
    haveI := point_maximal W (a j) (hn j)
    exact (Ideal.isCoprime_of_isMaximal fun e => hij (ha (integrals_inj W e))).pow
  have he : (∏ i, pointIntegralIdeal W (a i))^2 = ⨅ i, I i := by
    rw [← Finset.prod_pow]
    simpa only [Finset.mem_univ, ciInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=I) (fun i _ j _ hij => hpair hij))
  let crt : (W.CoordinateRing ⧸ ⨅ i, I i) ≃ₐ[K] (∀ i, W.CoordinateRing ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f:=Ideal.quotientInfRingEquivPiQuotient I hpair) (fun _ => rfl)
  let ec := (Ideal.quotientEquivAlgOfEq K he).trans crt
  haveI (i : ι) : Module.Finite K (W.CoordinateRing ⧸ I i) := (point_square_min W _ (hn i)).1
  refine ⟨Module.Finite.of_surjective ec.symm.toLinearMap ec.symm.surjective,?_⟩
  rw [ec.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
  simp [I,point_square_length W _ (hn _),Nat.mul_comm]

end OrbitSeven
