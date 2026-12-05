import KeyaiFormal.OrbitSeven.FreePoleLower

/-! An arbitrary finite rational fibre gives a degree obstruction, provided
another regular coordinate distinguishes the selected points. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven.FreeFibreLower
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

private theorem at_sum {x y : K} {p : W.Nonsingular x y} {ι : Type*}
    (s : Finset ι) (fs : ι → W.FunctionField) (vs : ι → K)
    (h : ∀ i ∈ s, At W p (fs i) (vs i)) : At W p (∑ i ∈ s,fs i) (∑ i ∈ s,vs i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty,map_zero] using at_const W p (0:K)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact at_add W (h a (Finset.mem_insert_self ..))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem specialized {Q : W.Point} {F X : W.FunctionField} {r x : K}
    (hf : HasFiniteValue W F r Q) (hx : HasFiniteValue W X x Q)
    {m : ℕ} (coef : Fin m → K[X])
    (hrel : ∑ i, aeval F (coef i)*X^(i:ℕ)=0) :
    ∑ i, (coef i).eval r*x^(i:ℕ)=0 := by
  cases Q with
  | zero => exact hf.elim
  | some a b p =>
    have powValue (n : ℕ) : At W p (X^n) (x^n) := by
      induction n with
      | zero => simpa only [pow_zero,map_one] using at_const W p (1:K)
      | succ n ih => simpa only [pow_succ] using at_mul W ih hx
    have h := at_sum W Finset.univ (fun i : Fin m => aeval F (coef i)*X^(i:ℕ))
      (fun i => (coef i).eval r*x^(i:ℕ)) (fun i _ => at_mul W (at_poly W hf _) (powValue _))
    rw [hrel] at h
    exact finite_value_unique W h (by simpa only [map_zero] using at_const W p (0:K))

/-- Polynomial coefficient uniqueness over the values of a function on one
fibre. There are m distinct values of the second function X on that fibre. -/
theorem no_relation {m : ℕ} (F X : W.FunctionField) (r : K) (points : Fin m → W.Point)
    (labels : Fin m → K) (vals : ∀ i, HasFiniteValue W F r (points i))
    (coords : ∀ i, HasFiniteValue W X (labels i) (points i))
    (inj : Function.Injective labels) (nconst : F ≠ algebraMap K W.FunctionField r)
    (coef : Fin m → K[X]) (hrel : ∑ i, aeval F (coef i)*X^(i:ℕ)=0) :
    ∀ i, coef i = 0 := by
  classical
  by_cases hm : m=0
  · subst m; intro i; exact Fin.elim0 i
  suffices aux : ∀ (n : ℕ) (p : Fin m → K[X]),
      (∑ i, (p i).natDegree) = n → (∑ i, aeval F (p i)*X^(i:ℕ))=0 → ∀ i, p i=0 by
    exact aux _ coef rfl hrel
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hn he
    let sp : K[X] := ∑ i : Fin m, monomial (i:ℕ) ((p i).eval r)
    have zeros (i : Fin m) : sp.eval (labels i)=0 := by
      simpa only [sp,eval_finsetSum,eval_monomial] using
        specialized W (vals i) (coords i) p he
    have deg : sp.natDegree < m := Nat.lt_of_le_of_lt
      (natDegree_sum_le_of_forall_le Finset.univ _ (n:=m-1) (fun i _ =>
        (natDegree_monomial_le ..).trans (by have := i.isLt; omega))) (by omega)
    have hsp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero sp inj zeros (by simpa using deg)
    have hev (i : Fin m) : (p i).eval r=0 := by
      have h := congrArg (fun q : K[X] => q.coeff (i:ℕ)) hsp
      simpa only [sp,finsetSum_coeff,coeff_monomial,Fin.val_inj,Finset.sum_ite_eq',
        Finset.mem_univ,if_true,coeff_zero] using h
    have hd (i : Fin m) : Polynomial.X - C r ∣ p i := dvd_iff_isRoot.mpr (hev i)
    choose q eq using hd
    by_cases hq : ∀ i, q i=0
    · intro i; rw [eq i,hq i,mul_zero]
    obtain ⟨j,hj⟩ := not_forall.mp hq
    have lower (i : Fin m) (hqi : q i ≠ 0) : (p i).natDegree = 1+(q i).natDegree := by
      rw [eq i,natDegree_mul (X_sub_C_ne_zero _) hqi,natDegree_X_sub_C]
    have lt : (∑ i, (q i).natDegree) < n := by
      rw [←hn]
      apply Finset.sum_lt_sum
      · intro i _
        by_cases hi : q i=0
        · simp [hi]
        · rw [lower i hi]; omega
      · exact ⟨j,Finset.mem_univ _,by rw [lower j hj]; omega⟩
    have hf : F - algebraMap K W.FunctionField r ≠ 0 := sub_ne_zero.mpr nconst
    have he' : (F-algebraMap K W.FunctionField r) * (∑ i, aeval F (q i)*X^(i:ℕ)) = 0 := by
      rw [Finset.mul_sum]
      convert he using 1
      apply Finset.sum_congr rfl
      intro i _
      rw [eq i,map_mul,map_sub,aeval_X,aeval_C,mul_assoc]
    exact (hq (ih _ lt q rfl ((mul_eq_zero.mp he').resolve_left hf))).elim

/-- Having a regular rational value r prevents a nonconstant F from being
algebraic over the ground field. No algebraic-closedness hypothesis is used. -/
theorem transcendental_of_value (F : W.FunctionField) (r : K) (Q : W.Point)
    (v : HasFiniteValue W F r Q) (hne : F ≠ algebraMap K W.FunctionField r) :
    Transcendental K F := by
  cases Q with
  | zero => exact v.elim
  | some x y p =>
    apply transcendental_iff.mpr
    intro f hf
    by_contra hn
    obtain ⟨q,e,hq⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn r
    rw [e,map_mul,map_pow,map_sub,aeval_X,aeval_C] at hf
    have hqF := (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))
    have hval := at_poly W v q
    rw [hqF] at hval
    exact hq (dvd_iff_isRoot.mpr (finite_value_unique W hval (by
      simpa only [map_zero] using at_const W p (0:K))))

end OrbitSeven.FreeFibreLower
