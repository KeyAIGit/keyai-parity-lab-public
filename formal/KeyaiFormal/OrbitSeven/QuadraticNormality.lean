import KeyaiFormal.OrbitSeven.OddNormalForm
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace OrbitSeven.QuadraticNormality
open Polynomial
variable {K : Type*} [Field K]

/-- Discriminant smoothness on the short Weierstrass cubic gives the
squarefree input in the denominator argument. -/
theorem short_cubic_squarefree (W : WeierstrassCurve K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    Squarefree ((X:K[X])^3+C W.a₄*X+C W.a₆) := by
  let a := W.a₄
  let b := W.a₆
  let D := 4*a^3+27*b^2
  have hn : D≠0 := by
    intro e
    apply W.isUnit_Δ.ne_zero
    simp only [WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈,h₁,h₂,h₃]
    dsimp [D,a,b] at e
    linear_combination -16*e
  apply Polynomial.Separable.squarefree
  apply (Polynomial.separable_def' _).mpr
  let A : K[X] := 27*C b-18*C a*X
  let B : K[X] := 4*C a^2 - 9*C b*X + 6*C a*X^2
  refine ⟨C D⁻¹*A,C D⁻¹*B,?_⟩
  have der : derivative ((X:K[X])^3+C W.a₄*X+C W.a₆) = 3*X^2+C a := by
    simp [a]
    rw [map_ofNat]
    ring
  have cert : A*((X:K[X])^3+C W.a₄*X+C W.a₆) + B*(3*X^2+C a)=C D := by
    dsimp [D,A,B,a,b]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [der,mul_assoc,mul_assoc,←mul_add,cert,←map_mul,inv_mul_cancel₀ hn,map_one]

/-- For a squarefree h, a rational s with h s² polynomial is itself polynomial.
This is the denominator step in normality of y²=h on the smooth short model. -/
theorem polynomial_of_square_times_squarefree (h : K[X]) (hsq : Squarefree h) (s : RatFunc K)
    (hs : ∃ g : K[X], algebraMap K[X] _ g = algebraMap K[X] (RatFunc K) h * s^2) :
    ∃ b : K[X], algebraMap K[X] (RatFunc K) b = s := by
  obtain ⟨g,he⟩ := hs
  let φ := algebraMap K[X] (RatFunc K)
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  have nz : φ s.denom ≠ 0 := by simpa only [map_zero] using inj.ne s.denom_ne_zero
  have hh : s.denom^2 ∣ h*s.num^2 := by
    refine ⟨g,inj ?_⟩
    change φ (h*s.num^2) = φ (s.denom^2*g)
    change φ g = φ h * s^2 at he
    rw [←s.num_div_denom] at he
    change φ g = φ h * (φ s.num / φ s.denom)^2 at he
    rw [map_mul,map_mul,map_pow,map_pow,he]
    field_simp
  have cop : IsCoprime (s.denom^2) (s.num^2) := s.isCoprime_num_denom.symm.pow
  have hu : IsUnit s.denom := hsq _ (by simpa only [←sq] using cop.dvd_of_dvd_mul_right hh)
  obtain ⟨d,hd⟩ := hu
  refine ⟨s.num * (↑d⁻¹ : K[X]),?_⟩
  calc
    φ (s.num * (↑d⁻¹ : K[X])) = φ s.num / φ s.denom := by
      rw [map_mul,←hd,div_eq_mul_inv, map_units_inv]
    _ = s := s.num_div_denom

/-- Over the rational function field, integral conjugates in a quadratic
presentation force both rational coefficients to be polynomials. -/
theorem coefficients_of_integral_conjugates_of_two_ne_zero (h2 : (2:K)≠0) {M : Type*} [Field M]
    [Algebra (RatFunc K) M] [Algebra K[X] M] [IsScalarTower K[X] (RatFunc K) M]
    (h : K[X]) (hsq : Squarefree h) (y : M) (hy : y^2=algebraMap K[X] M h)
    (r s : RatFunc K)
    (hplus : IsIntegral K[X] (algebraMap (RatFunc K) M r + algebraMap _ M s*y))
    (hminus : IsIntegral K[X] (algebraMap (RatFunc K) M r - algebraMap _ M s*y)) :
    (∃ a : K[X], algebraMap K[X] (RatFunc K) a=r) ∧
      (∃ b : K[X], algebraMap K[X] (RatFunc K) b=s) := by
  let φ := algebraMap (RatFunc K) M
  let ψ := algebraMap K[X] M
  let χ := algebraMap K[X] (RatFunc K)
  have tower (c : K[X]) : φ (χ c)=ψ c := (IsScalarTower.algebraMap_apply K[X] (RatFunc K) M c).symm
  have ha : IsIntegral K[X] (2*φ r) := by
    convert! hplus.add hminus using 1
    dsimp [φ]
    ring
  have inv2 : ψ (C (2:K)⁻¹) * 2 = 1 := by
    have e : ψ (C (2:K)⁻¹) * ψ (C (2:K)) = 1 := by
      rw [←map_mul,←map_mul,inv_mul_cancel₀ h2,map_one,map_one]
    simpa only [map_ofNat] using e
  have hr : IsIntegral K[X] (φ r) := by
    have hhalf : IsIntegral K[X] (ψ (C (2:K)⁻¹)) := isIntegral_algebraMap
    convert! hhalf.mul ha using 1
    rw [←mul_assoc,inv2,one_mul]
  have hh := (hplus.sub hr).pow 2
  have hs : IsIntegral K[X] (φ (χ h * s^2)) := by
    convert! hh using 1
    change φ (χ h * s^2) = (φ r + φ s * y - φ r)^2
    rw [map_mul,map_pow,tower,add_sub_cancel_left,mul_pow,hy,mul_comm]
  exact ⟨IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff φ.injective).mp hr),
    polynomial_of_square_times_squarefree h hsq s
      (IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algebraMap_iff φ.injective).mp hs))⟩


theorem coefficients_of_integral_conjugates [CharZero K] {M : Type*} [Field M]
    [Algebra (RatFunc K) M] [Algebra K[X] M] [IsScalarTower K[X] (RatFunc K) M]
    (h : K[X]) (hsq : Squarefree h) (y : M) (hy : y^2=algebraMap K[X] M h)
    (r s : RatFunc K)
    (hplus : IsIntegral K[X] (algebraMap (RatFunc K) M r + algebraMap _ M s*y))
    (hminus : IsIntegral K[X] (algebraMap (RatFunc K) M r - algebraMap _ M s*y)) :
    (∃ a : K[X], algebraMap K[X] (RatFunc K) a=r) ∧
      (∃ b : K[X], algebraMap K[X] (RatFunc K) b=s) :=
  coefficients_of_integral_conjugates_of_two_ne_zero (by norm_num) h hsq y hy r s hplus hminus

end OrbitSeven.QuadraticNormality
