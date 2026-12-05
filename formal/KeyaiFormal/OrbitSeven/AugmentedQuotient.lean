import KeyaiFormal.OrbitSeven.EqualSumQuotient
import KeyaiFormal.OrbitSeven.MultiplicityExtension

open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors BigOperators
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

private theorem points_coprime (P Q : W.Point) (hne : P≠Q) :
    IsCoprime (pointIntegralIdeal W P) (pointIntegralIdeal W Q) := by
  by_cases hp : P=0
  · subst P
    change IsCoprime 1 _
    exact isCoprime_one_left
  by_cases hq : Q=0
  · subst Q
    change IsCoprime _ 1
    exact isCoprime_one_right
  haveI := point_maximal W P hp
  haveI := point_maximal W Q hq
  exact Ideal.isCoprime_of_isMaximal (fun e => hne (integrals_inj W e))

private theorem point_prod_avoids {r : ℕ} (a : Fin r → W.Point) (P : W.Point)
    (hp : P≠0) (h : P ∉ Set.range a) : ¬(∏ i, pointIntegralIdeal W (a i)) ≤ pointIntegralIdeal W P := by
  intro le
  have maxP := point_maximal W P hp
  obtain ⟨j,_,hj⟩ := maxP.isPrime.prod_le.mp le
  by_cases aj : a j=0
  · rw [aj] at hj
    apply maxP.ne_top
    exact top_unique (by simpa only [Ideal.one_eq_top] using (show (1:Ideal W.CoordinateRing) ≤ _ from hj))
  · exact h ⟨j,integrals_inj W ((point_maximal W _ aj).eq_of_le maxP.ne_top hj)⟩

/-- The extra mark on each side may be O or may repeat an existing same-side
point. Only the original affine marks are assigned values ±1. -/
theorem augmented_quotient {m : ℕ} (a b : Fin m → W.Point) (az : ∀ i,a i≠0)
    (bz : ∀ i,b i≠0) (u v : W.Point)
    (dis : Disjoint (Set.range (Fin.cons (α:=fun _ => W.Point) u a)) (Set.range (Fin.cons (α:=fun _ => W.Point) v b)))
    (sum : ∑ i, Fin.cons (α:=fun _ => W.Point) u a i = ∑ i, Fin.cons (α:=fun _ => W.Point) v b i) :
    ∃ F : W.FunctionFieldˣ,
      denominatorIdeal W (F:W.FunctionField) = pointIntegralIdeal W v * ∏ i,pointIntegralIdeal W (b i) ∧
      denominatorIdeal W (F:W.FunctionField)⁻¹ = pointIntegralIdeal W u * ∏ i,pointIntegralIdeal W (a i) ∧
      BalancedFibres.Prescribes W a b ((1-(F:W.FunctionField))/(1+F)) := by
  classical
  let A := Fin.cons (α:=fun _ => W.Point) u a
  let B := Fin.cons (α:=fun _ => W.Point) v b
  obtain ⟨F,e⟩ := principal_ratio_of_sum_eq W Finset.univ Finset.univ A B sum
  have hc : IsCoprime (∏ i,pointIntegralIdeal W (A i)) (∏ i,pointIntegralIdeal W (B i)) := by
    apply IsCoprime.prod_left
    intro i _
    apply IsCoprime.prod_right
    intro j _
    exact points_coprime W _ _ (fun he => Set.disjoint_left.mp dis ⟨i,rfl⟩ ⟨j,he.symm⟩)
  have ee := congrArg Units.val e
  rw [Units.val_mul,product_coe,product_coe,coe_toPrincipalIdeal,mul_comm] at ee
  obtain ⟨den,num⟩ := denominator_pair_of_relative_ideal W _ _ F hc ee.symm
  have half {X Y : Fin (m+1) → W.Point} (disj : Disjoint (Set.range X) (Set.range Y))
      {f : W.FunctionField} (nf : f≠0) (h₁ : denominatorIdeal W f=∏ i,pointIntegralIdeal W (Y i))
      (h₂ : denominatorIdeal W f⁻¹=∏ i,pointIntegralIdeal W (X i))
      (i : Fin (m+1)) (xi : X i≠0) : HasFiniteValue W f 0 (X i) := by
    apply zero_of_denominator_ideals W xi f nf
    · rw [h₁]
      exact point_prod_avoids W Y (X i) xi (Set.disjoint_left.mp disj ⟨i,rfl⟩)
    · rw [h₂]
      exact product_le_factor W X i
  refine ⟨F,?_,?_,?_,?_⟩
  · simpa only [Fin.prod_univ_succ, B,Fin.cons_zero,Fin.cons_succ] using den
  · simpa only [Fin.prod_univ_succ, A,Fin.cons_zero,Fin.cons_succ] using num
  · intro i
    have hz : HasFiniteValue W (F:W.FunctionField) 0 (a i) := half (X:=A) (Y:=B) dis F.ne_zero den num i.succ (az i)
    cases eq : a i with
    | zero => exact (az i eq).elim
    | some x y p => rw [eq] at hz; exact mobius_at_zero W hz
  · intro i
    have nz : HasFiniteValue W (F:W.FunctionField)⁻¹ 0 (b i) :=
      half (X:=B) (Y:=A) dis.symm (inv_ne_zero F.ne_zero) num (by simpa only [inv_inv] using den) i.succ (bz i)
    cases eq : b i with
    | zero => exact (bz i eq).elim
    | some x y p => rw [eq] at nz; exact mobius_at_pole W F.ne_zero nz

end OrbitSeven.PrescribedDivisors
