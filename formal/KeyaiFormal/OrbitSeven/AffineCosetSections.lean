import KeyaiFormal.OrbitSeven.OrbitDivisors
import KeyaiFormal.OrbitSeven.OrbitLabels
import Mathlib.Algebra.Algebra.Pi

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators nonZeroDivisors Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

noncomputable def pointIntegralIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x y _ => CoordinateRing.XYIdeal W x (C y)

omit [DecidableEq K] in
private theorem pointIdeal_coe (P : W.Point) :
    ((pointIdeal W P : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = pointIntegralIdeal W P := by
  cases P with
  | zero => change 1 = FractionalIdeal.coeIdealHom _ _ 1; rw [map_one]
  | some x y p => exact CoordinateRing.XYIdeal'_eq p

theorem integrals_inj {P Q : W.Point} (he : pointIntegralIdeal W P = pointIntegralIdeal W Q) :
    P = Q := by
  have hi : pointIdeal W P = pointIdeal W Q := Units.ext (by rw [pointIdeal_coe,pointIdeal_coe,he])
  apply Point.toClass_injective
  apply Additive.toMul.injective
  have hc (R : W.Point) : (Point.toClass R).toMul = ClassGroup.mk W.FunctionField (pointIdeal W R) := by
    cases R with
    | zero => exact (map_one _).symm
    | some x y p => rfl
  rw [hc,hc,hi]

noncomputable def pointResidueEquiv (P : W.Point) (hp : P ≠ 0) :
    (W.CoordinateRing ⧸ pointIntegralIdeal W P) ≃ₐ[K] K := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y p => exact CoordinateRing.quotientXYIdealEquiv p.1

omit [DecidableEq K] in
theorem point_maximal (P : W.Point) (hp : P ≠ 0) : (pointIntegralIdeal W P).IsMaximal := by
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact (pointResidueEquiv W P hp).toRingEquiv.toMulEquiv.isField (Field.toIsField K)

theorem disjoint_sections_coprime {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → W.Point)
    (b : κ → W.Point) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hdis : Disjoint (Set.range a) (Set.range b)) {f g : W.CoordinateRing}
    (hf : Ideal.span {f} = ∏ i, pointIntegralIdeal W (a i)) (hg : Ideal.span {g} = ∏ i, pointIntegralIdeal W (b i)) :
    IsCoprime f g := by
  rw [← Ideal.isCoprime_span_singleton_iff,hf,hg]
  apply IsCoprime.prod_left
  intro i _
  apply IsCoprime.prod_right
  intro j _
  haveI := point_maximal W _ (ha i)
  haveI := point_maximal W _ (hb j)
  exact Ideal.isCoprime_of_isMaximal fun e =>
    Set.disjoint_left.mp hdis (Set.mem_range_self _) ⟨j,(integrals_inj W e).symm⟩

variable {ι : Type*} [Fintype ι]

/-- The quotient by the product of distinct affine rational point ideals is the
    product of their residue fields, by the Chinese remainder theorem. -/
noncomputable def quotientProductEquiv (a : ι → W.Point) (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0) :
    (W.CoordinateRing ⧸ ∏ i, pointIntegralIdeal W (a i)) ≃ₐ[K] (ι → K) := by
  let I := fun i => pointIntegralIdeal W (a i)
  have hpair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    haveI := point_maximal W (a i) (hn i)
    haveI := point_maximal W (a j) (hn j)
    exact Ideal.isCoprime_of_isMaximal fun e => hij (ha (integrals_inj W e))
  have heq : (∏ i, I i) = ⨅ i, I i := by
    simpa only [Finset.mem_univ,ciInf_pos] using
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=I) (fun i _ j _ hij => hpair hij))
  let crt : (W.CoordinateRing ⧸ ⨅ i, I i) ≃ₐ[K] (∀ i, W.CoordinateRing ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient I hpair) (fun _ => rfl)
  exact (Ideal.quotientEquivAlgOfEq K heq).trans (crt.trans (AlgEquiv.piCongrRight (fun i => pointResidueEquiv W (a i) (hn i))))

/-- When a reduced finite set sums to zero, its affine product ideal has a
    nonzero generator whose algebra norm has degree exactly its cardinality. -/
theorem section_of_zero_sum (a : ι → W.Point) (ha : Function.Injective a) (hn : ∀ i, a i ≠ 0)
    (hs : ∑ i, a i = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ Ideal.span {f} = ∏ i, pointIntegralIdeal W (a i) ∧
      (Algebra.norm K[X] f).natDegree = Fintype.card ι := by
  classical
  let J := ∏ i, pointIdeal W (a i)
  have hco : ((J : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ) :
      FractionalIdeal W.CoordinateRing⁰ W.FunctionField) = (∏ i, pointIntegralIdeal W (a i) : Ideal W.CoordinateRing) := by
    change Units.coeHom _ (∏ i, pointIdeal W (a i)) = FractionalIdeal.coeIdealHom _ _ (∏ i, pointIntegralIdeal W (a i))
    rw [map_prod,map_prod]
    exact Finset.prod_congr rfl (fun i _ => pointIdeal_coe W (a i))
  have hj : ClassGroup.mk W.FunctionField J = 1 := by
    dsimp only [J]
    rw [class_product,hs,map_zero]
    rfl
  obtain ⟨f,hf,heq⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hco).mp hj
  refine ⟨f,hf,heq.symm,?_⟩
  calc
    _ = Module.finrank K (W.CoordinateRing ⧸ Ideal.span {f}) :=
      (finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hf).symm
    _ = Module.finrank K (ι → K) := ((Ideal.quotientEquivAlgOfEq K heq.symm).trans
      (quotientProductEquiv W a ha hn)).toLinearEquiv.finrank_eq
    _ = _ := Module.finrank_fintype_fun_eq_card K

omit [DecidableEq K] in
theorem eval_kernel_eq_pointIdeal {x y : K} (p : W.Nonsingular x y) :
    RingHom.ker (evalPoint W p.1) = pointIntegralIdeal W (.some _ _ p) := by
  symm
  apply (point_maximal W _ (Point.some_ne_zero p)).eq_of_le
  · exact RingHom.ker_ne_top _
  · change Ideal.span {CoordinateRing.XClass W x,CoordinateRing.YClass W (C y)} ≤ _
    rw [Ideal.span_le,Set.insert_subset_iff,Set.singleton_subset_iff]
    constructor
    · change evalPoint W p.1 (CoordinateRing.XClass W x) = 0
      rw [CoordinateRing.XClass,evalPoint,AdjoinRoot.evalEval_mk]
      simp [Polynomial.evalEval]
    · change evalPoint W p.1 (CoordinateRing.YClass W (C y)) = 0
      rw [CoordinateRing.YClass,evalPoint,AdjoinRoot.evalEval_mk]
      simp [Polynomial.evalEval]

/-- A generator of the product of simple point ideals vanishes at exactly the
    prescribed affine rational points. -/
theorem section_vanishes_iff (a : ι → W.Point) (hn : ∀ i, a i ≠ 0)
    {f : W.CoordinateRing} (heq : Ideal.span {f} = ∏ i, pointIntegralIdeal W (a i))
    {x y : K} (p : W.Nonsingular x y) :
    evalPoint W p.1 f = 0 ↔ (.some x y p : W.Point) ∈ Set.range a := by
  have hmax := point_maximal W _ (Point.some_ne_zero p)
  rw [← RingHom.mem_ker,eval_kernel_eq_pointIdeal W p,← Ideal.span_singleton_le_iff_mem,heq,hmax.isPrime.prod_le]
  constructor
  · rintro ⟨i,_,hle⟩
    exact ⟨i,integrals_inj W ((point_maximal W _ (hn i)).eq_of_le hmax.ne_top hle)⟩
  · rintro ⟨i,e⟩
    exact ⟨i,Finset.mem_univ _,(congrArg (pointIntegralIdeal W) e).le⟩

/-- Both cosets admit polynomial sections on the affine curve with the
    predicted norm degree and exactly the prescribed rational zero sets. -/
theorem coset_section {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ)
    (hi : H.index=2) (c : (ZMod q)ˣ) (P : W.Point) (hp : addOrderOf P=q) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ (Algebra.norm K[X] f).natDegree = (q-1)/2 ∧
      (∀ {x y} (p : W.Nonsingular x y), evalPoint W p.1 f = 0 ↔
        (.some x y p : W.Point) ∈ Set.range (cosetPoint H c P)) := by
  letI : Fintype H := Fintype.ofFinite H
  let a := cosetPoint H c P
  have hn := cosetPoint_ne_zero H c P hp
  obtain ⟨f,hf,ideq,deg⟩ := section_of_zero_sum W a (cosetPoint_injective H c P hp) hn
    (sum_coset_points_zero hq H hi c P hp)
  refine ⟨f,hf,deg.trans ?_,fun p => section_vanishes_iff W a hn ideq p⟩
  have hc := H.card_mul_index
  rw [hi,Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units, Nat.card_eq_fintype_card (α := H)] at hc
  omega

end OrbitSeven
