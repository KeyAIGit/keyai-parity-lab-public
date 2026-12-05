import KeyaiFormal.OrbitSeven.OddValues
import KeyaiFormal.OrbitSeven.QuadraticInterpolation
import KeyaiFormal.OrbitSeven.TorsionTriple

/-! The affine divisor of a nonvertical line is reduced of length three when it
contains three distinct rational points. This also applies to its reflection. -/
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K] (W : Affine K)

/-- The line section y+s*x+t in the actual coordinate ring. -/
def line (s t : K) : W.CoordinateRing :=
  (C s * X + C t) • 1 + (1:K[X]) • CoordinateRing.mk W Y

theorem line_ne_zero (s t : K) : line W s t ≠ 0 := by
  intro h
  exact one_ne_zero (CoordinateRing.smul_basis_eq_zero h).2

theorem line_colength (s t : K) :
    Module.finrank K (W.CoordinateRing ⧸ Ideal.span {line W s t}) = 3 := by
  rw [finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) (line_ne_zero W s t)]
  apply natDegree_eq_of_degree_eq_some
  rw [line,CoordinateRing.degree_norm_smul_basis, degree_one]
  norm_num only [nsmul_zero,zero_add]
  apply max_eq_right
  calc
    2 • (C s * X + C t).degree ≤ 2 • (1 : WithBot ℕ) := nsmul_le_nsmul_right degree_linear_le 2
    _ ≤ 3 := by decide

theorem eval_line {x y : K} (p : W.Equation x y) (s t : K) :
    evalPoint W p (line W s t) = y+s*x+t := by
  simp only [line,CoordinateRing.smul,mul_one,map_add,map_mul]
  simp only [evalPoint,AdjoinRoot.evalEval_mk,Polynomial.evalEval,eval_X,
    eval_C,eval_one,one_mul]
  ring

private def evalAlg {x y : K} (p : W.Equation x y) : W.CoordinateRing →ₐ[K] K :=
  {evalPoint W p with
    commutes' c := by
      change evalPoint W p (CoordinateRing.mk W (C (C c))) = c
      rw [evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]}

private theorem eval_xpoly {x y : K} (p : W.Equation x y) (q : K[X]) :
    evalAlg W p (CoordinateRing.mk W (C q)) = q.eval x := by
  change evalPoint W p _ = _
  rw [evalPoint,AdjoinRoot.evalEval_mk]; simp [Polynomial.evalEval]

/-- Evaluation at the three points is an algebra isomorphism from the coordinate
ring of the line section onto three copies of the ground field. The conclusion
includes scheme multiplicities, not just the number of rational points. -/
theorem line_section_split {s t x₀ x₁ x₂ : K}
    (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (p₀ : W.Equation x₀ (-(s*x₀+t))) (p₁ : W.Equation x₁ (-(s*x₁+t)))
    (p₂ : W.Equation x₂ (-(s*x₂+t))) :
    ∃ e : (W.CoordinateRing ⧸ Ideal.span {line W s t}) ≃ₐ[K] K×K×K,
      ∀ f, e (Ideal.Quotient.mk _ f) = (evalPoint W p₀ f,evalPoint W p₁ f,evalPoint W p₂ f) := by
  let I : Ideal W.CoordinateRing := Ideal.span {line W s t}
  let E := (evalAlg W p₀).prod ((evalAlg W p₁).prod (evalAlg W p₂))
  have hker : I ≤ RingHom.ker E.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (eval_line W p₀ s t).trans (by change _ = (0:K); ring)
    · exact (eval_line W p₁ s t).trans (by change _ = (0:K); ring)
    · exact (eval_line W p₂ s t).trans (by change _ = (0:K); ring)
  let m := Ideal.Quotient.liftₐ I E hker
  have hm (f : W.CoordinateRing) :
      m (Ideal.Quotient.mk _ f) = (evalPoint W p₀ f,evalPoint W p₁ f,evalPoint W p₂ f) := rfl
  have hs : Function.Surjective m := by
    rintro ⟨a,b,c⟩
    obtain ⟨q,_,h₀,h₁,h₂⟩ := exists_quadratic_interpolant d₀₁ d₀₂ d₁₂ a b c
    use Ideal.Quotient.mk _ (CoordinateRing.mk W (C q))
    rw [hm]
    exact Prod.ext ((eval_xpoly W p₀ q).trans h₀)
      (Prod.ext ((eval_xpoly W p₁ q).trans h₁) ((eval_xpoly W p₂ q).trans h₂))
  have hd : Module.finrank K (W.CoordinateRing ⧸ I) = 3 := line_colength W _ _
  haveI : Module.Finite K (W.CoordinateRing ⧸ I) := Module.finite_of_finrank_pos (hd ▸ by decide)
  have hdim : Module.finrank K (W.CoordinateRing ⧸ I) = Module.finrank K (K×K×K) := by simp [hd]
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=m.toLinearMap) hdim).mpr hs
  exact ⟨AlgEquiv.ofBijective m ⟨hi,hs⟩,hm⟩

private theorem coprime_of_unit_mod {R : Type*} [CommRing R] {a b : R}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {b}) a)) : IsCoprime a b := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective v
  have hm : 1-a*u ∈ Ideal.span ({b}:Set R) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_one,map_mul,hv,sub_self]
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨u,w,by linear_combination -hw⟩

/-- The actual quotient of the two line sections, in the function field. -/
def chordQuotient (s t : K) : W.FunctionField :=
  algebraMap _ _ (line W (-s) (-t)) / algebraMap _ _ (line W s t)

/-- The denominator ideal of a rational function in the affine chart. -/
def denominatorIdeal (f : W.FunctionField) : Ideal W.CoordinateRing where
  carrier := {r | ∃ a : W.CoordinateRing,
    algebraMap W.CoordinateRing W.FunctionField a = algebraMap _ _ r * f}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro r u ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,add_mul]⟩
  smul_mem' := by
    rintro c r ⟨a,ha⟩
    exact ⟨c*a,by simp only [smul_eq_mul,map_mul,ha,mul_assoc]⟩

theorem denominatorIdeal_reduced {a b : W.CoordinateRing}
    (hc : IsCoprime a b) (hb : b ≠ 0) :
    denominatorIdeal W (algebraMap _ _ a / algebraMap _ _ b) = Ideal.span {b} := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have hi : Function.Injective φ := IsFractionRing.injective ..
  have hfb : φ b ≠ 0 := fun h => hb (hi (h.trans (map_zero φ).symm))
  ext r
  change (∃ u, φ u = φ r*(φ a/φ b)) ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨u,hu⟩
    have e : r*a = b*u := hi (by
      rw [map_mul,map_mul,hu]; field_simp)
    exact hc.symm.dvd_of_dvd_mul_right ⟨u,e⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u*a,by simp only [map_mul]; field_simp⟩

variable [CharZero K] [DecidableEq K] {P : W.Point}

/-- The chord and its reflection have no common base point anywhere on the
affine curve, even after base change. -/
theorem orbit_lines_coprime (h₁ : W.a₁=0) (h₃ : W.a₃=0) (T : SevenTriple W P) :
    IsCoprime (line W (-T.s) (-T.t)) (line W T.s T.t) := by
  obtain ⟨e,he⟩ := line_section_split W T.d₀₁ T.d₀₂ T.d₁₂
    (oppositeEquation W h₁ h₃ T.p₀.1) (oppositeEquation W h₁ h₃ T.p₁.1)
    (oppositeEquation W h₁ h₃ T.p₂.1)
  let A := line W (-T.s) (-T.t)
  have H {x : K} (p : W.Equation x (-(T.s*x+T.t))) (hn : T.s*x+T.t ≠ 0) :
      IsUnit (evalPoint W p A) := by
    apply isUnit_iff_ne_zero.mpr
    rw [show evalPoint W p A = -2*(T.s*x+T.t) by
      exact (eval_line W p _ _).trans (by ring)]
    exact mul_ne_zero (by norm_num) hn
  apply coprime_of_unit_mod
  let g := Ideal.Quotient.mk (Ideal.span {line W T.s T.t}) A
  have hu : IsUnit (e g) := by
    rw [show e g = _ from he A]
    obtain ⟨v₀,e₀⟩ := isUnit_iff_exists_inv.mp (H (oppositeEquation W h₁ h₃ T.p₀.1) T.n₀)
    obtain ⟨v₁,e₁⟩ := isUnit_iff_exists_inv.mp (H (oppositeEquation W h₁ h₃ T.p₁.1) T.n₁)
    obtain ⟨v₂,e₂⟩ := isUnit_iff_exists_inv.mp (H (oppositeEquation W h₁ h₃ T.p₂.1) T.n₂)
    exact isUnit_iff_exists_inv.mpr ⟨(v₀,v₁,v₂),Prod.ext e₀ (Prod.ext e₁ e₂)⟩
  simpa using hu.map e.symm

/-- The denominator ideal of the actual rational function cuts out exactly the
three opposite orbit points, each with local length one (three field factors). -/
theorem orbit_affine_poles (h₁ : W.a₁=0) (h₃ : W.a₃=0) (T : SevenTriple W P) :
    ∃ e : (W.CoordinateRing ⧸ denominatorIdeal W (chordQuotient W T.s T.t)) ≃ₐ[K] K×K×K,
      ∀ f, e (Ideal.Quotient.mk _ f) =
        (evalPoint W (oppositeEquation W h₁ h₃ T.p₀.1) f,
         evalPoint W (oppositeEquation W h₁ h₃ T.p₁.1) f,
         evalPoint W (oppositeEquation W h₁ h₃ T.p₂.1) f) := by
  have hd := denominatorIdeal_reduced W (orbit_lines_coprime W h₁ h₃ T) (line_ne_zero W T.s T.t)
  change denominatorIdeal W (chordQuotient W T.s T.t) = _ at hd
  rw [hd]
  exact line_section_split W T.d₀₁ T.d₀₂ T.d₁₂ _ _ _

end OrbitSeven.FreePole
