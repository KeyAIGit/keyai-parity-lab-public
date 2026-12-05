import KeyaiFormal.OrbitSeven.FreePoleSeparator

/-! A quadratic in the affine abscissa over K(F) cannot vanish if F separates
the two triples: specialization at F=1 gives three distinct roots. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- The x-coordinate in the actual function field. -/
def affineX : W.FunctionField :=
  algebraMap _ _ (CoordinateRing.mk W (C X))

abbrev At {x y : K} (p : W.Nonsingular x y) (f : W.FunctionField) (k : K) :=
  HasFiniteValue W f k (.some x y p)

theorem at_const {x y : K} (p : W.Nonsingular x y) (c : K) :
    At W p (algebraMap K W.FunctionField c) c := by
  refine ⟨algebraMap K W.CoordinateRing c,1,by rw [map_one]; exact one_ne_zero,?_,?_⟩
  · rw [map_one,mul_one,← IsScalarTower.algebraMap_apply]
  · rw [map_one,mul_one]
    change evalPoint W p.1 (CoordinateRing.mk W (C (C c))) = c
    rw [evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]

private theorem at_x {x y : K} (p : W.Nonsingular x y) : At W p (affineX W) x := by
  refine ⟨CoordinateRing.mk W (C X),1,by rw [map_one]; exact one_ne_zero,?_,?_⟩
  · rw [map_one,mul_one]; rfl
  · change evalPoint W p.1 (CoordinateRing.mk W (C X)) = _
    rw [map_one,mul_one,evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]

theorem at_add {x y : K} {p : W.Nonsingular x y} {f g : W.FunctionField} {u v : K}
    (hf : At W p f u) (hg : At W p g v) : At W p (f+g) (u+v) := by
  obtain ⟨a,b,hb,fa,va⟩ := hf
  obtain ⟨c,d,hd,fc,vc⟩ := hg
  exact ⟨a*d+c*b,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
    by simp only [map_add,map_mul,fa,fc]; ring,
    by simp only [map_add,map_mul,va,vc]; ring⟩

theorem at_mul {x y : K} {p : W.Nonsingular x y} {f g : W.FunctionField} {u v : K}
    (hf : At W p f u) (hg : At W p g v) : At W p (f*g) (u*v) := by
  obtain ⟨a,b,hb,fa,va⟩ := hf
  obtain ⟨c,d,hd,fc,vc⟩ := hg
  exact ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero hb hd,
    by simp only [map_mul,fa,fc]; ring,by simp only [map_mul,va,vc]; ring⟩

theorem at_poly {x y : K} {p : W.Nonsingular x y} {F : W.FunctionField} {u : K}
    (hf : At W p F u) (q : K[X]) : At W p (aeval F q) (q.eval u) := by
  induction q using Polynomial.induction_on' with
  | add q r ih jh =>
    simpa only [map_add,eval_add] using at_add W ih jh
  | monomial n c =>
    have hp (n : ℕ) : At W p (F^n) (u^n) := by
      induction n with
      | zero => simpa only [pow_zero,map_one] using at_const W p (1:K)
      | succ n ih => simpa only [pow_succ] using at_mul W ih hf
    simpa only [aeval_monomial,eval_monomial] using at_mul W (at_const W p c) (hp n)

private theorem specialize_relation {x y : K} (p : W.Nonsingular x y) (F : W.FunctionField)
    (hf : At W p F 1) (a b c : K[X])
    (h : aeval F a + aeval F b*affineX W + aeval F c*(affineX W)^2 = 0) :
    a.eval 1 + b.eval 1*x + c.eval 1*x^2 = 0 := by
  have hx := at_x W p
  have hxsq := at_mul W hx hx
  have v := at_add W (at_add W (at_poly W hf a) (at_mul W (at_poly W hf b) hx))
    (at_mul W (at_poly W hf c) hxsq)
  simp only [← sq,h] at v
  exact finite_value_unique W v (by simpa only [map_zero] using at_const W p (0:K))

omit [DecidableEq K] in
private theorem triple_vanish {x y z a b c : K} (dxy : x ≠ y) (dxz : x ≠ z) (dyz : y ≠ z)
    (hx : a+b*x+c*x^2=0) (hy : a+b*y+c*y^2=0) (hz : a+b*z+c*z^2=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have e₁ : (x-y)*(b+c*(x+y))=0 := by linear_combination hx-hy
  have e₂ : (x-z)*(b+c*(x+z))=0 := by linear_combination hx-hz
  have h₁ := (mul_eq_zero.mp e₁).resolve_left (sub_ne_zero.mpr dxy)
  have h₂ := (mul_eq_zero.mp e₂).resolve_left (sub_ne_zero.mpr dxz)
  have h₃ : c*(y-z)=0 := by linear_combination h₁-h₂
  obtain rfl := (mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr dyz)
  simp_all

private theorem sum_natDegree_decrease (a b c : K[X])
    (a' b' c' : K[X]) (ha : a=(X-C 1)*a') (hb : b=(X-C 1)*b') (hc : c=(X-C 1)*c')
    (hne : ¬(a'=0 ∧ b'=0 ∧ c'=0)) :
    a'.natDegree + b'.natDegree + c'.natDegree < a.natDegree+b.natDegree+c.natDegree := by
  have card (q : K[X]) : ((X-C 1)*q).natDegree = if q=0 then 0 else 1+q.natDegree := by
    split_ifs with h
    · simp [h]
    · rw [natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C]
  rw [ha,hb,hc,card,card,card]
  split_ifs with e₁ e₂ e₃ <;> simp_all <;> omega

variable [CharZero K] {P : W.Point}

/-- No nontrivial polynomial relation of x-degree at most two exists between
such an F and the abscissa. This applies to arbitrary rational functions. -/
theorem no_quadratic_relation (F : W.FunctionField) (T : SevenTriple W P)
    (vals : ∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
      HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q))
    (a b c : K[X])
    (h : aeval F a + aeval F b*affineX W + aeval F c*(affineX W)^2 = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have v₀ := vals P (Set.mem_insert _ _)
  have v₁ := (vals (2 • P) (by simp)).1
  have v₂ := (vals (4 • P) (by simp)).1
  have n₀ := v₀.2
  have v₀' := v₀.1
  rw [T.eq₀] at v₀'
  rw [T.eq₁] at v₁
  rw [T.eq₂] at v₂
  have hF : F ≠ 1 := by
    intro hf
    rw [hf,T.eq₀,Point.neg_some] at n₀
    have hp := at_const W ((nonsingular_neg _ _).mpr T.p₀) (1:K)
    rw [map_one] at hp
    have hv := finite_value_unique W n₀ hp
    norm_num at hv
  suffices aux : ∀ (n : ℕ) (a b c : K[X]), a.natDegree+b.natDegree+c.natDegree=n →
      aeval F a + aeval F b*affineX W + aeval F c*(affineX W)^2 = 0 → a=0 ∧ b=0 ∧ c=0 by
    exact aux _ a b c rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b c hn he
    have hr := triple_vanish T.d₀₁ T.d₀₂ T.d₁₂
      (specialize_relation W T.p₀ F v₀' a b c he)
      (specialize_relation W T.p₁ F v₁ a b c he)
      (specialize_relation W T.p₂ F v₂ a b c he)
    obtain ⟨a',ea⟩ := dvd_iff_isRoot.mpr hr.1
    obtain ⟨b',eb⟩ := dvd_iff_isRoot.mpr hr.2.1
    obtain ⟨c',ec⟩ := dvd_iff_isRoot.mpr hr.2.2
    by_cases hz : a'=0 ∧ b'=0 ∧ c'=0
    · simp [ea,eb,ec,hz.1,hz.2.1,hz.2.2]
    have hn' := sum_natDegree_decrease a b c a' b' c' ea eb ec hz
    have hu : (F-1)*(aeval F a' + aeval F b'*affineX W + aeval F c'*(affineX W)^2) = 0 := by
      rw [ea,eb,ec] at he
      simp only [map_mul,map_sub,aeval_X,map_one] at he
      linear_combination he
    exact (hz (ih _ (hn ▸ hn') a' b' c' rfl
      ((mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hF)))).elim

end OrbitSeven.FreePole
