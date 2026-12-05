import KeyaiFormal.OrbitSeven.OddValues
import KeyaiFormal.OrbitSeven.ReflectChart

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
open OrbitSeven.InfinityChart
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

private theorem restrict_scalar (p : K[X]) (f : W.CoordinateRing) :
    restrictAffine W h₁ h₂ h₃ (p • f) =
      p.eval₂ (coeffMap W.a₄ W.a₆) (xAffine W.a₄ W.a₆) * restrictAffine W h₁ h₂ h₃ f := by
  rw [CoordinateRing.smul, map_mul]
  congr 1
  simp only [restrictAffine, CoordinateRing.mk, AdjoinRoot.lift_mk, eval₂_C, coe_eval₂RingHom]

private theorem reflect_eval (a b : K) (p : K[X]) :
    reflectOutside a b (p.eval₂ (coeffMap a b) (xAffine a b)) =
      p.eval₂ (coeffMap a b) (xAffine a b) := by
  rw [Polynomial.hom_eval₂, reflectOutside_x]
  have h : (reflectOutside a b).comp (coeffMap a b) = coeffMap a b :=
    RingHom.ext (reflectOutside_coeff a b)
  rw [h]

theorem restrict_reflection (f : W.CoordinateRing) :
    restrictAffine W h₁ h₂ h₃ (reflectY W h₁ h₃ f) =
      reflectOutside W.a₄ W.a₆ (restrictAffine W h₁ h₂ h₃ f) := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  rw [reflectY_on_basis, map_sub, map_add, map_add, restrict_scalar, restrict_pure,
    map_one, mul_one, reflect_eval, map_mul, reflect_eval, reflectOutside_y, mul_neg, sub_eq_add_neg]

theorem oddPart_pole_bound (f : W.CoordinateRing) (d : ℕ) (hf : HasPoleAtMost W h₁ h₂ h₃ f d) :
    HasPoleAtMost W h₁ h₂ h₃ (oddPart W h₁ h₃ f) d := by
  let a := W.a₄
  let b := W.a₆
  let j := restrictAffine W h₁ h₂ h₃
  obtain ⟨g,hg⟩ := hf
  have hr := reflectOutside_preserves_pole a b d (j f) ⟨g,hg⟩
  obtain ⟨h, hh⟩ := hr
  refine ⟨toGerm a b (MvPolynomial.C (2:K)⁻¹) * (g-h), ?_⟩
  rw [oddPart, restrict_scalar, eval₂_C, map_sub, restrict_reflection]
  change incl a b (_ * (g - h)) = T a b ^ d * (coeffMap a b _ * (j f - reflectOutside a b (j f)))
  rw [map_mul, map_sub, hg, hh]
  change coeffMap a b (2:K)⁻¹ * (T a b ^ d * j f - T a b ^ d * reflectOutside a b (j f)) = _
  ring

/-- Three opposite pairs with exact labels. The original separator is arbitrary. -/
theorem separator_line_horizontal [CharZero K] (f : W.CoordinateRing)
    (hd : HasPoleAtMost W h₁ h₂ h₃ f 6) {s t x₀ x₁ x₂ : K}
    (d₀₁ : x₀ ≠ x₁) (d₀₂ : x₀ ≠ x₂) (d₁₂ : x₁ ≠ x₂)
    (p₀ : W.Equation x₀ (s*x₀+t)) (p₁ : W.Equation x₁ (s*x₁+t))
    (p₂ : W.Equation x₂ (s*x₂+t))
    (v₀ : evalPoint W p₀ f = 1) (v₁ : evalPoint W p₁ f = 1)
    (v₂ : evalPoint W p₂ f = 1)
    (n₀ : evalPoint W (oppositeEquation W h₁ h₃ p₀) f = -1)
    (n₁ : evalPoint W (oppositeEquation W h₁ h₃ p₁) f = -1)
    (n₂ : evalPoint W (oppositeEquation W h₁ h₃ p₂) f = -1) : s = 0 := by
  exact three_point_line_horizontal W h₁ h₂ h₃ (oddPart W h₁ h₃ f)
    (oddPart_is_odd W h₁ h₃ f) (oddPart_pole_bound W h₁ h₂ h₃ f 6 hd)
    d₀₁ d₀₂ d₁₂ p₀ p₁ p₂
    (evalPoint_oddPart_pair W h₁ h₃ p₀ f v₀ n₀).1
    (evalPoint_oddPart_pair W h₁ h₃ p₁ f v₁ n₁).1
    (evalPoint_oddPart_pair W h₁ h₃ p₂ f v₂ n₂).1

end OrbitSeven
