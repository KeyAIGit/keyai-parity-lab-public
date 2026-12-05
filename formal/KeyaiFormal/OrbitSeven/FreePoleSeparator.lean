import KeyaiFormal.OrbitSeven.FreePoleAtInfinity

/-! The unconstrained-pole separator (s*x+t)/y. Its six marked values
are finite, and its entire affine polar scheme has length three. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K] (W : Affine K)

private def affineLinear (s t : K) : W.CoordinateRing := (C s * X + C t) • 1
private def Ycoord : W.CoordinateRing := CoordinateRing.mk W Y

private theorem affineLinear_eval {x y : K} (p : W.Equation x y) (s t : K) :
    evalPoint W p (affineLinear W s t) = s*x+t := by
  rw [affineLinear,CoordinateRing.smul,mul_one,evalPoint,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

private theorem Ycoord_eval {x y : K} (p : W.Equation x y) :
    evalPoint W p (Ycoord W) = y := by
  rw [Ycoord,evalPoint,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

private theorem affineLinear_neg (s t : K) :
    affineLinear W (-s) (-t) = -affineLinear W s t := by
  unfold affineLinear
  rw [← neg_smul]
  congr 1
  simp only [map_neg]; ring

private theorem line_eq (s t : K) : line W s t = affineLinear W s t + Ycoord W := by
  simp [line,affineLinear,Ycoord]

private theorem Ycoord_line : Ycoord W = line W 0 0 := by
  simp [line_eq,affineLinear]

/-- Finite value on the affine chart, via a representative whose denominator
is invertible at the point. The separate chart at infinity is treated below. -/
def HasFiniteValue [DecidableEq K] (f : W.FunctionField) (k : K) :
    W.Point → Prop
  | .zero => False
  | .some _ _ p => ∃ a b : W.CoordinateRing, evalPoint W p.1 b ≠ 0 ∧
      algebraMap _ _ a = f * algebraMap W.CoordinateRing W.FunctionField b ∧
      evalPoint W p.1 a = k * evalPoint W p.1 b

private theorem values_unique_at {x y : K} (p : W.Nonsingular x y) {u v : K} {f : W.FunctionField}
    (a b c d : W.CoordinateRing) (hb : evalPoint W p.1 b ≠ 0)
    (hd : evalPoint W p.1 d ≠ 0)
    (ha : algebraMap _ _ a = f * algebraMap W.CoordinateRing W.FunctionField b)
    (hc : algebraMap _ _ c = f * algebraMap W.CoordinateRing W.FunctionField d)
    (h₁ : evalPoint W p.1 a = u * evalPoint W p.1 b)
    (h₂ : evalPoint W p.1 c = v * evalPoint W p.1 d) : u = v := by
  have eq : a*d = c*b := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
    rw [map_mul,map_mul,ha,hc]; ring)
  have h := congrArg (evalPoint W p.1) eq
  simp only [map_mul,h₁,h₂] at h
  apply mul_right_cancel₀ (mul_ne_zero hb hd)
  linear_combination h

theorem finite_value_unique [DecidableEq K] {p : W.Point} {u v : K} {f : W.FunctionField} :
    HasFiniteValue W f u p → HasFiniteValue W f v p → u = v := by
  cases p with
  | zero => exact False.elim
  | some x y p =>
    rintro ⟨a,b,hb,ha,h₁⟩ ⟨c,d,hd,hc,h₂⟩
    exact values_unique_at W p a b c d hb hd ha hc h₁ h₂

/-- The Möbius transform of the chord quotient with values +1 and −1. -/
def separator (s t : K) : W.FunctionField :=
  algebraMap _ _ (affineLinear W s t) / algebraMap _ _ (Ycoord W)

private theorem Ycoord_ne_zero : Ycoord W ≠ 0 := Ycoord_line W ▸ line_ne_zero W 0 0

theorem ratio_value [DecidableEq K] {p : W.Nonsingular x y}
    (r : K) (a b : W.CoordinateRing) (he : evalPoint W p.1 a = r * evalPoint W p.1 b)
    (hb : evalPoint W p.1 b ≠ 0) :
    HasFiniteValue W (algebraMap _ _ a / algebraMap W.CoordinateRing W.FunctionField b)
      r (.some x y p) := by
  have h0 : b ≠ 0 := fun h => hb (h ▸ map_zero _)
  have hφ : algebraMap W.CoordinateRing W.FunctionField b ≠ 0 := fun h =>
    h0 (IsFractionRing.injective _ W.FunctionField (h.trans (map_zero _).symm))
  exact ⟨a,b,hb,(div_mul_cancel₀ _ hφ).symm,he⟩

variable [CharZero K] [DecidableEq K] {P : W.Point}

private theorem affineLinear_coprime (h₁ : W.a₁=0) (h₃ : W.a₃=0) (T : SevenTriple W P) :
    IsCoprime (affineLinear W T.s T.t) (Ycoord W) := by
  obtain ⟨u,v,h⟩ := orbit_lines_coprime W h₁ h₃ T
  rw [line_eq,line_eq,affineLinear_neg] at h
  exact ⟨v-u,u+v,by linear_combination h⟩

/-- The affine polar scheme of this exact six-value separator is cut out by Y.
Its length is three, counted over the base field. -/
theorem separator_affine_poles (h₁ : W.a₁=0) (h₃ : W.a₃=0) (T : SevenTriple W P) :
    denominatorIdeal W (separator W T.s T.t) = Ideal.span {CoordinateRing.mk W Y} ∧
    Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W (separator W T.s T.t)) = 3 := by
  have h := denominatorIdeal_reduced W (affineLinear_coprime W h₁ h₃ T) (Ycoord_ne_zero W)
  change denominatorIdeal W (separator W T.s T.t) = Ideal.span {Ycoord W} at h
  exact ⟨h,by rw [h,Ycoord_line]; exact line_colength W _ _⟩

omit [CharZero K] in
/-- The same rational function has both sets of finite marked values under
the actual point-group negation and multiplication. -/
theorem separator_orbit_values (h₁ : W.a₁=0) (h₃ : W.a₃=0) (T : SevenTriple W P) :
    let F := separator W T.s T.t
    ∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
      HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q) := by
  let a := affineLinear W T.s T.t
  let b := Ycoord W
  have atPair {x : K} (p : W.Nonsingular x (T.s*x+T.t)) (hy : T.s*x+T.t ≠ 0) :
      HasFiniteValue W (separator W T.s T.t) 1 (.some _ _ p) ∧
      HasFiniteValue W (separator W T.s T.t) (-1) (-(Point.some _ _ p)) := by
    constructor
    · exact ratio_value W 1 a b (by rw [affineLinear_eval,Ycoord_eval,one_mul])
        (by rw [show b = Ycoord W from rfl,Ycoord_eval]; exact hy)
    · rw [Point.neg_some]
      apply ratio_value W (-1) a b
      · rw [affineLinear_eval,Ycoord_eval]
        simp [negY,h₁,h₃]
      · rw [Ycoord_eval]
        simpa only [negY,h₁,h₃,zero_mul,sub_zero,neg_ne_zero] using hy
  dsimp only
  intro Q hQ
  rcases hQ with rfl | rfl | hQ
  · exact Eq.mpr (congrArg (fun R =>
      HasFiniteValue W (separator W T.s T.t) 1 R ∧
      HasFiniteValue W (separator W T.s T.t) (-1) (-R)) T.eq₀) (atPair T.p₀ T.n₀)
  · rw [T.eq₁]; exact atPair T.p₁ T.n₁
  · obtain rfl : Q = 4 • P := hQ
    rw [T.eq₂]; exact atPair T.p₂ T.n₂

open OrbitSeven.InfinityChart
open scoped OrbitSeven.InfinityChart

omit [CharZero K] [DecidableEq K] in
/-- At O the separator has a regular representative with value zero.
The equality on the chart overlap identifies this germ with the affine ratio. -/
theorem separator_at_infinity (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (s t : K) :
    ∃ g : Germ W.a₄ W.a₆, IsLocalRing.residue _ g = 0 ∧
      incl _ _ g * restrictAffine W h₁ h₂ h₃ (Ycoord W) =
      restrictAffine W h₁ h₂ h₃ (affineLinear W s t) := by
  let a := W.a₄
  let b := W.a₆
  refine ⟨chartLine a b s t-1,by rw [map_sub,chartLine_residue,map_one,sub_self],?_⟩
  have hc := chartLine_on_overlap W h₁ h₂ h₃ s t
  rw [line_eq,map_add] at hc
  have hY : restrictAffine W h₁ h₂ h₃ (Ycoord W) = yAffine a b := by
    change restrictAffine W h₁ h₂ h₃ (CoordinateRing.mk W Y) = _
    simp only [restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_X,a,b]
  rw [hY] at hc ⊢
  rw [map_sub,map_one,sub_mul,one_mul,hc,add_sub_cancel_right]

omit [CharZero K] [DecidableEq K] in
/-- A finite-pole prescription: pole scheme length on the affine chart plus
a true extension of the same fraction as a germ at O. -/
def RegularAtInfinityWithPoleLength (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (f : W.FunctionField) (k : ℕ) : Prop :=
  Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W f) = k ∧
  ∃ (g : Germ W.a₄ W.a₆) (a b : W.CoordinateRing), b ≠ 0 ∧
    IsUnit (restrictAffine W h₁ h₂ h₃ b) ∧
    algebraMap _ _ a = f * algebraMap W.CoordinateRing W.FunctionField b ∧
    incl _ _ g * restrictAffine W h₁ h₂ h₃ b = restrictAffine W h₁ h₂ h₃ a

theorem separator_pole_length (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (T : SevenTriple W P) :
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ (separator W T.s T.t) 3 := by
  obtain ⟨g,_,eg⟩ := separator_at_infinity W h₁ h₂ h₃ T.s T.t
  refine ⟨(separator_affine_poles W h₁ h₃ T).2,g,affineLinear W T.s T.t,Ycoord W,
    Ycoord_ne_zero W,?_,?_,eg⟩
  · have hY : restrictAffine W h₁ h₂ h₃ (Ycoord W) = yAffine W.a₄ W.a₆ := by
      simp only [Ycoord,restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_X]
    rw [hY]
    have h := congrArg (incl W.a₄ W.a₆) (parameter_equation W.a₄ W.a₆)
    have hZU : Z W.a₄ W.a₆ * U W.a₄ W.a₆ = InfinityChart.T W.a₄ W.a₆ ^ 3 := by
      simpa only [map_mul,map_pow] using h
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨Z W.a₄ W.a₆,?_⟩
    rw [yAffine,← mul_assoc,hZU,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow]
  · change _ = (_/_) * _
    apply (div_mul_cancel₀ _ _).symm
    exact fun h => Ycoord_ne_zero W (IsFractionRing.injective _ W.FunctionField
      (h.trans (map_zero _).symm))

/-- On any order-seven orbit the six prescribed values are realized by a
rational function with three poles counted with multiplicity, all away from O. -/
theorem exists_free_separator (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (P : W.Point) (hp : addOrderOf P = 7) :
    ∃ F : W.FunctionField, RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F 3 ∧
      ∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
        HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q) := by
  obtain ⟨T⟩ := exists_sevenTriple W h₁ h₃ P hp
  exact ⟨_,separator_pole_length W h₁ h₂ h₃ T,separator_orbit_values W h₁ h₃ T⟩

end OrbitSeven.FreePole
