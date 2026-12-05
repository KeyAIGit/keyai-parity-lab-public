import KeyaiFormal.OrbitSeven.DoublePointLength

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators nonZeroDivisors
namespace OrbitSeven.PointJets

variable {K : Type*} [Field K] (W : Affine K)

private theorem finite_power (I : Ideal W.CoordinateRing)
    (hI : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) (r : ℕ) :
    Module.Finite K (W.CoordinateRing ⧸ I^r) := by
  have nz : I^r ≠ ⊥ := by
    intro e
    have h := hI.pow r
    rw [←FractionalIdeal.coeIdeal_pow,e,FractionalIdeal.coeIdeal_bot] at h
    exact not_isUnit_zero h
  let J := I^r
  let b := CoordinateRing.basis W
  let e := (J.quotientEquivPiSpan b nz).restrictScalars K
  haveI (i : Fin 2) : Module.Finite K (K[X] ⧸ Ideal.span {J.smithCoeffs b nz i}) :=
    (AdjoinRoot.powerBasis (J.smithCoeffs_ne_zero b nz i)).finite
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

private theorem power_length_step (I : Ideal W.CoordinateRing) (hp : I ≠ ⊤)
    (hI : IsUnit (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) (r : ℕ) :
    Module.finrank K (W.CoordinateRing ⧸ I^r) < Module.finrank K (W.CoordinateRing ⧸ I^(r+1)) := by
  have gt : I^(r+1) < I^r := by
    rw [pow_succ]
    apply lt_of_le_of_ne Ideal.mul_le_right
    intro eq
    have e : (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)^r *
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (I : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)^r * 1 := by
      rw [mul_one,←FractionalIdeal.coeIdeal_pow,← FractionalIdeal.coeIdeal_mul,eq]
    have oe := (hI.pow r).mul_left_cancel e
    apply hp
    apply (FractionalIdeal.coeIdeal_inj (K:=W.FunctionField)).mp
    rwa [FractionalIdeal.coeIdeal_top]
  let π := (Ideal.Quotient.factorₐ K gt.le).toLinearMap
  have hs : Function.Surjective π := Ideal.Quotient.factor_surjective gt.le
  haveI := finite_power W I hI r
  haveI := finite_power W I hI (r+1)
  have le := LinearMap.finrank_le_finrank_of_surjective hs
  apply lt_of_le_of_ne le
  intro eq
  obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt gt
  apply hx'
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq.symm).mpr hs
  change Ideal.Quotient.mk (I^r) x = π 0
  rw [map_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact hx

private theorem point_unit (P : W.Point) :
    IsUnit ((pointIntegralIdeal W P : Ideal W.CoordinateRing) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) := by
  cases P with
  | zero => rw [show pointIntegralIdeal W .zero = 1 from rfl,Ideal.one_eq_top,FractionalIdeal.coeIdeal_top]; exact isUnit_one
  | some x y p =>
    rw [show ((pointIntegralIdeal W (Point.some x y p) : Ideal W.CoordinateRing) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (CoordinateRing.XYIdeal' p :
      (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) from (CoordinateRing.XYIdeal'_eq p).symm]
    exact Units.isUnit _

private theorem power_growth (P : W.Point) (hp : P≠0) (a b : ℕ) :
    Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^a) + b ≤
      Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^(a+b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e := power_length_step W (pointIntegralIdeal W P) (point_maximal W P hp).ne_top
      (point_unit W P) (a+b)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih e)

/-- A rational smooth affine point has length r at thickness r, even in
positive characteristic or at a two-torsion point. -/
theorem point_power_length (P : W.Point) (hp : P≠0) (r : ℕ) :
    Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W P)^r) = r := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y p =>
    let pn : W.Nonsingular x (W.negY x y) := (W.nonsingular_neg ..).mpr p
    let I := pointIntegralIdeal W (.some _ _ p)
    let J := pointIntegralIdeal W (.some _ _ pn)
    let Xc := CoordinateRing.XClass W x
    have hx : Xc ≠ 0 := CoordinateRing.XClass_ne_zero x
    have nx : (Algebra.norm K[X] Xc).natDegree = 2 := by
      change (Algebra.norm K[X] (algebraMap K[X] W.CoordinateRing (X-C x))).natDegree=2
      rw [Algebra.norm_algebraMap_of_basis (CoordinateRing.basis W)]
      simp
    have hIJ : J*I=Ideal.span {Xc} := CoordinateRing.XYIdeal_neg_mul p
    have bulk : Module.finrank K (W.CoordinateRing ⧸ (J*I)^r) = 2*r := by
      rw [hIJ,Ideal.span_singleton_pow,finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) (pow_ne_zero r hx),
        map_pow,Polynomial.natDegree_pow,nx,Nat.mul_comm]
    have low (Q : W.Point) (hq : Q≠0) : r ≤ Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W Q)^r) := by
      have e := power_growth W Q hq 0 r
      rw [Nat.zero_add] at e
      omega
    have lI := low _ (Point.some_ne_zero p)
    change r ≤ Module.finrank K (W.CoordinateRing ⧸ I^r) at lI
    change Module.finrank K (W.CoordinateRing ⧸ I^r) = r
    by_cases e : J=I
    · rw [e,←pow_two,←pow_mul,show 2*r=r+r by omega] at bulk
      have v := power_growth W _ (Point.some_ne_zero p) r r
      change Module.finrank K (W.CoordinateRing ⧸ I^r)+r ≤ Module.finrank K (W.CoordinateRing ⧸ I^(r+r)) at v
      omega
    · haveI := point_maximal W _ (Point.some_ne_zero p)
      haveI := point_maximal W _ (Point.some_ne_zero pn)
      have hcop : IsCoprime J I := Ideal.isCoprime_of_isMaximal e
      haveI := finite_power W I (point_unit W _) r
      haveI := finite_power W J (point_unit W _) r
      let crt : (W.CoordinateRing ⧸ J^r*I^r) ≃ₐ[K]
          (W.CoordinateRing ⧸ J^r) × (W.CoordinateRing ⧸ I^r) :=
        AlgEquiv.ofRingEquiv (f:=Ideal.quotientMulEquivQuotientProd _ _ hcop.pow) (fun _ => rfl)
      have d := crt.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod,←mul_pow,bulk] at d
      have lJ := low _ (Point.some_ne_zero pn)
      change r ≤ Module.finrank K (W.CoordinateRing ⧸ J^r) at lJ
      omega

/-- Reduced rational points may be prescribed with different jet orders.
The affine quotient's dimension is the sum of these orders. -/
theorem weighted_point_length [DecidableEq K] {ι : Type*} [Fintype ι] (a : ι → W.Point)
    (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0) (r : ι → ℕ) :
    Module.Finite K (W.CoordinateRing ⧸ ∏ i, (pointIntegralIdeal W (a i))^(r i)) ∧
    Module.finrank K (W.CoordinateRing ⧸ ∏ i, (pointIntegralIdeal W (a i))^(r i)) = ∑ i,r i := by
  classical
  let I := fun i => (pointIntegralIdeal W (a i))^(r i)
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    haveI := point_maximal W (a i) (hn i)
    haveI := point_maximal W (a j) (hn j)
    exact (Ideal.isCoprime_of_isMaximal fun e => hij (ha (integrals_inj W e))).pow
  have he : (∏ i, I i) = ⨅ i, I i := by
    simpa only [Finset.mem_univ, ciInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=I) (fun i _ j _ hij => hpair hij))
  let crt : (W.CoordinateRing ⧸ ⨅ i, I i) ≃ₐ[K] (∀ i, W.CoordinateRing ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f:=Ideal.quotientInfRingEquivPiQuotient I hpair) (fun _ => rfl)
  let ec := (Ideal.quotientEquivAlgOfEq K he).trans crt
  haveI (i : ι) : Module.Finite K (W.CoordinateRing ⧸ I i) := finite_power W _ (point_unit W _) _
  refine ⟨Module.Finite.of_surjective ec.symm.toLinearMap ec.symm.surjective,?_⟩
  rw [ec.toLinearEquiv.finrank_eq,Module.finrank_pi_fintype]
  simp only [I,point_power_length W _ (hn _)]

end OrbitSeven.PointJets
