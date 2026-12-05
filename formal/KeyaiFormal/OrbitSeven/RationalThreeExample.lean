import KeyaiFormal.OrbitSeven.SmoothFieldDichotomy
import KeyaiFormal.OrbitSeven.FreePoleUpper
import KeyaiFormal.OrbitSeven.MobiusLength

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.RationalThreeExample
open FreePole
abbrev W : Affine ℚ := ⟨0,0,0,0,16⟩
private instance : W.IsElliptic := ⟨by norm_num [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,
  WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]⟩
private theorem pp : W.Nonsingular 0 4 := by
  rw [nonsingular_iff',equation_iff]
  norm_num [W]
private theorem pq : W.Nonsingular 0 (-4) := by
  rw [nonsingular_iff',equation_iff]
  norm_num [W]

def P : W.Point := .some 0 4 pp
def Q : W.Point := .some 0 (-4) pq

private abbrev A := W.CoordinateRing
private abbrev M := W.FunctionField
private abbrev φ := algebraMap A M
private abbrev xc : A := CoordinateRing.mk W (C X)
private abbrev yc : A := CoordinateRing.mk W Y
private abbrev x : M := affineX W
private abbrev y : M := affineY W
def slope : M := (y-4)/x
def separator : M := (1-slope)/(1+slope)

private theorem curve : y^2=x^3+16 := by
  simpa only [show W.a₄=0 from rfl,show W.a₆=16 from rfl,map_zero,map_ofNat,
    zero_mul,add_zero] using xy_equation W rfl rfl rfl

private theorem xn : x≠0 := by
  intro h
  have h' : xc=0 := IsFractionRing.injective A M (h.trans (map_zero φ).symm)
  apply (X_ne_zero (R:=ℚ))
  apply (CoordinateRing.smul_basis_eq_zero (W':=W) (p:=X) (q:=0) ?_).1
  rw [zero_smul,add_zero,CoordinateRing.smul,mul_one]
  exact h'

private theorem eval_x {a b : ℚ} (p : W.Nonsingular a b) : evalPoint W p.1 xc = a := by
  rw [evalPoint,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]
private theorem eval_y {a b : ℚ} (p : W.Nonsingular a b) : evalPoint W p.1 yc = b := by
  rw [evalPoint,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

private theorem alt_nonzero : y+4≠0 := by
  intro h
  have e : yc+4=0 := IsFractionRing.injective A M (by
    change φ (yc+4) = φ 0
    rw [map_add,map_ofNat,map_zero]
    exact h)
  have ev := congrArg (evalPoint W pp.1) e
  rw [map_add,map_ofNat,map_zero,eval_y pp] at ev
  norm_num at ev

private theorem denom_ne : x+y-4≠0 := by
  intro h
  have e : xc+yc-4=0 := IsFractionRing.injective A M (by
    change φ (xc+yc-4) = φ 0
    rw [map_sub,map_add,map_ofNat,map_zero]
    exact h)
  have ev := congrArg (evalPoint W pq.1) e
  rw [map_sub,map_add,map_ofNat,map_zero,eval_y pq,eval_x pq] at ev
  norm_num at ev

private theorem slope_eq : slope=x^2/(y+4) := by
  apply (div_eq_div_iff xn alt_nonzero).mpr
  linear_combination curve
private theorem slope_one : 1+slope≠0 := by
  intro h
  apply denom_ne
  dsimp [slope] at h
  field_simp [xn] at h
  linear_combination h

private theorem frac1 : separator=(x-y+4)/(x+y-4) := by
  rw [separator,slope,one_sub_div xn,one_add_div xn,div_div_div_cancel_right₀ xn]
  congr 1 <;> ring

private theorem frac2 : separator=(y+4-x^2)/(y+4+x^2) := by
  rw [separator,slope_eq,one_sub_div alt_nonzero,one_add_div alt_nonzero,
    div_div_div_cancel_right₀ alt_nonzero]

theorem values : HasFiniteValue W separator 1 P ∧ HasFiniteValue W separator (-1) Q := by
  constructor
  · have hb : evalPoint W pp.1 (yc+4+xc^2) ≠ 0 := by
      rw [map_add,map_add,map_ofNat,map_pow,eval_y pp,eval_x pp]
      norm_num
    refine ⟨yc+4-xc^2,yc+4+xc^2,hb,?_,?_⟩
    · rw [map_sub,map_add,map_add,map_add,map_pow,map_ofNat,frac2]
      change y+4-x^2 = (y+4-x^2)/(y+4+x^2)*(y+4+x^2)
      have hn : y+4+x^2≠0 := by
        intro e
        have e' : yc+4+xc^2=0 := IsFractionRing.injective A M (by
          change φ (yc+4+xc^2) = φ 0
          rw [map_add,map_add,map_pow,map_ofNat,map_zero]; exact e)
        exact hb (e' ▸ map_zero _)
      rw [div_mul_cancel₀ _ hn]
    · rw [map_sub,map_add,map_add,map_add,map_pow,map_ofNat,eval_y pp,eval_x pp]
      norm_num
  · have hb : evalPoint W pq.1 (xc+yc-4) ≠ 0 := by
      rw [map_sub,map_add,map_ofNat,eval_x pq,eval_y pq]
      norm_num
    refine ⟨xc-yc+4,xc+yc-4,hb,?_,?_⟩
    · rw [map_add,map_sub,map_sub,map_add,map_ofNat,frac1]
      change x-y+4 = (x-y+4)/(x+y-4)*(x+y-4)
      rw [div_mul_cancel₀ _ denom_ne]
    · rw [map_add,map_sub,map_sub,map_add,map_ofNat,eval_x pq,eval_y pq]
      norm_num

private theorem slope_rank_bound : Module.rank (IntermediateField.adjoin ℚ {slope}) M ≤ 2 := by
  let L := IntermediateField.adjoin ℚ {slope}
  let t : L := ⟨slope,IntermediateField.mem_adjoin_simple_self ℚ slope⟩
  letI : IsScalarTower ℚ L M := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let B := IntermediateField.adjoin L {x}
  have tx : slope*x = y-4 := div_mul_cancel₀ _ xn
  have ye : y=slope*x+4 := by linear_combination -tx
  have memX : x∈B := IntermediateField.mem_adjoin_simple_self L x
  have memT : slope∈B := B.algebraMap_mem t
  have mem4 : (4:M) ∈ B := B.natCast_mem 4
  have gen : B=⊤ := affine_mem W L B memX (by
    change y ∈ B
    rw [ye]
    exact B.add_mem (B.mul_mem memT memX) mem4)
  let p : L[X] := X^2 - (C (t^2)*X + C (8*t))
  have deg : p.degree = 2 := by
    dsimp only [p]
    rw [degree_sub_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · rw [degree_X_pow]
      exact degree_linear_le.trans_lt (by decide)
  have pn : p≠0 := by intro h; rw [h,degree_zero] at deg; contradiction
  have eval : aeval x p=0 := by
    simp only [p,map_sub,map_add,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
    change x^2-(slope^2*x+8*slope)=0
    apply (mul_eq_zero.mp ?_).resolve_right xn
    have ce := curve
    rw [ye] at ce
    linear_combination -ce
  have intx : IsIntegral L x := isAlgebraic_iff_isIntegral.mp ⟨p,pn,eval⟩
  have mn : (minpoly L x).natDegree ≤ 2 := natDegree_le_of_degree_le
    ((minpoly.degree_le_of_ne_zero L x pn eval).trans deg.le)
  have eq : Module.finrank L M = (minpoly L x).natDegree := by
    rw [← IntermediateField.finrank_top',←gen,IntermediateField.adjoin.finrank intx]
  letI : Module.Finite L M := Module.finite_of_finrank_pos (eq ▸ minpoly.natDegree_pos intx)
  change Module.rank L M ≤ _
  rw [← Module.finrank_eq_rank]
  exact_mod_cast eq ▸ mn

/-- The displayed function has field degree two. No group-size or catalogue
assumption enters the proof. -/
theorem degree_two : Module.rank (IntermediateField.adjoin ℚ {separator}) M = 2 := by
  have upper : Module.rank (IntermediateField.adjoin ℚ {separator}) M ≤ 2 := by
    letI κ := (inferInstance : Algebra ℚ M)
    letI : CharZero M := charZero_of_injective_algebraMap (algebraMap ℚ M).injective
    have hm := @PrescribedDivisors.mobius_adjoin ℚ M _ _ _ κ slope slope_one
    change Module.rank (IntermediateField.adjoin ℚ {(1-slope)/(1+slope)}) M ≤ 2
    exact congrArg (fun T : IntermediateField ℚ M => Module.rank T M ≤ 2) hm |>.mpr slope_rank_bound
  have pqne : P≠Q := by
    intro he
    have := (Point.some.inj he).2
    norm_num at this
  have dis : Disjoint (Set.range (fun _ : Fin 1 => P)) (Set.range (fun _ : Fin 1 => Q)) := by
    simp [pqne]
  have low : ¬ Module.rank (IntermediateField.adjoin ℚ {separator}) M ≤ 1 := by
    intro h
    have e := (PrescribedDivisors.smooth_sharp_degree_iff W rfl rfl rfl
      (fun _ : Fin 1 => P) (fun _ : Fin 1 => Q) (Function.injective_of_subsingleton _)
      (Function.injective_of_subsingleton _) (fun _ => Point.some_ne_zero pp) (fun _ => Point.some_ne_zero pq) dis).mp
      ⟨separator,⟨fun _ => values.1,fun _ => values.2⟩,by simpa using h⟩
    simpa using pqne (by simpa using e)
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (lt_of_le_of_lt upper (show (2:Cardinal)<Cardinal.aleph0 from Cardinal.natCast_lt_aleph0 (n:=2)))
  rw [hn] at low upper ⊢
  have nu : n≤2 := by exact_mod_cast upper
  have nl : ¬n≤1 := fun h => low (by exact_mod_cast h)
  have := (show n=2 by omega)
  exact_mod_cast this

private theorem line_degree (s t : ℚ) : (Algebra.norm ℚ[X] (line W s t)).natDegree=3 := by
  rw [← finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) (line_ne_zero W s t),
    line_colength]

private theorem line_eq_coords (s t : ℚ) : line W s t =
    algebraMap ℚ A s * xc + algebraMap ℚ A t + yc := by
  dsimp [line]
  rw [CoordinateRing.smul,mul_one,one_smul]
  simp only [map_add,map_mul]
  rfl

private theorem reg_at_length : RegularAtInfinityWithPoleLength W rfl rfl rfl separator
    (Module.finrank ℚ (A ⧸ denominatorIdeal W separator)) := by
  let n := line W (-1) (-4)
  let d := line W 1 (-4)
  have dn : d≠0 := line_ne_zero W _ _
  have dn' : φ d≠0 := by simpa only [map_zero] using (IsFractionRing.injective A M).ne dn
  have en : φ n = -x+y-4 := by
    rw [show n=line W (-1) (-4) from rfl,line_eq_coords]
    simp only [map_add,map_neg,map_one,map_ofNat,neg_one_mul]
    change -x+-4+y=_
    ring
  have ed : φ d = x+y-4 := by
    rw [show d=line W 1 (-4) from rfl,line_eq_coords]
    simp only [map_add,map_neg,map_one,map_ofNat,one_mul]
    change x+-4+y=_
    ring
  obtain ⟨g,eg,hu⟩ := infinity_ratio_of_equal_degree W rfl rfl rfl
    (line_ne_zero W (-1) (-4)) dn ((line_degree _ _).trans (line_degree _ _).symm)
  refine ⟨rfl,-(g:_),-n,d,dn,hu,?_,?_⟩
  · rw [map_neg,en,ed,frac1,div_mul_cancel₀ _ denom_ne]
    ring
  · have e := map_neg (InfinityChart.incl W.a₄ W.a₆) (g : InfinityChart.Germ W.a₄ W.a₆)
    rw [e,map_neg,neg_mul,eg]

/-- The same explicit separator is regular at infinity and has exactly
two affine poles counted with multiplicity. -/
theorem regular_and_length_two : RegularAtInfinityWithPoleLength W rfl rfl rfl separator 2 := by
  let k := Module.finrank ℚ (A ⧸ denominatorIdeal W separator)
  letI := QuadraticNormality.smooth_affine_normal W rfl rfl rfl
  have hi := PrescribedDivisors.affine_length_le_rank_of_normal W separator
  rw [degree_two] at hi
  have le : k ≤ 2 := by exact_mod_cast hi
  have ne := PrescribedDivisors.ne_one_of_minus_value W values.2
  have low := free_length_lower W rfl rfl rfl (fun _ : Fin 1 => P)
    (Function.injective_of_subsingleton _) (fun _ => Point.some_ne_zero pp) separator k
    reg_at_length ne (fun _ => values.1)
  rw [Fintype.card_fin] at low
  have neq : k≠1 := by
    intro e
    have dif := PrescribedDivisors.sums_eq_of_sharp_polar_length W rfl rfl rfl
      (fun _ : Fin 1 => P) (fun _ : Fin 1 => Q)
      (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
      (fun _ => Point.some_ne_zero pp) (fun _ => Point.some_ne_zero pq) separator
      (by simpa only [Fintype.card_fin,←e] using reg_at_length) ⟨fun _ => values.1,fun _ => values.2⟩
    have dp : P=Q := by simpa using dif
    have dy := (Point.some.inj dp).2
    norm_num at dy
  have ek : k=2 := by omega
  exact ek ▸ reg_at_length

end OrbitSeven.RationalThreeExample
