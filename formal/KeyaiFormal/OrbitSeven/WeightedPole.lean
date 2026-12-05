import KeyaiFormal.OrbitSeven.EvenPole

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

private theorem split_parts (h2 : (2:K) ≠ 0) (p q : K[X]) :
    evenPart W h₁ h₃ (p • (1:W.CoordinateRing) + q • CoordinateRing.mk W Y) = p • 1 ∧
    oddPart W h₁ h₃ (p • (1:W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      q • CoordinateRing.mk W Y := by
  have htwo : C (2:K)⁻¹ + C (2:K)⁻¹ = (1:K[X]) := by
    rw [← map_add,←two_mul,mul_inv_cancel₀ h2,map_one]
  simp only [evenPart,oddPart,reflectY_on_basis,smul_add,smul_sub]
  constructor
  · rw [show ∀ a b : W.CoordinateRing, a+b+(a-b)=a+a by intros; abel,←add_smul,htwo,one_smul]
  · rw [show ∀ a b : W.CoordinateRing, a+b-(a-b)=b+b by intros; abel,←add_smul,htwo,one_smul]

theorem add_bounds {f g : W.CoordinateRing} (d : ℕ)
    (hf : HasPoleAtMost W h₁ h₂ h₃ f d) (hg : HasPoleAtMost W h₁ h₂ h₃ g d) :
    HasPoleAtMost W h₁ h₂ h₃ (f+g) d := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,by rw [map_add, map_add, mul_add, hu, hv]⟩

/-- The projective local pole filtration on the entire affine coordinate ring
    agrees with the one read off from the degree of its polynomial norm. -/
theorem pole_iff_norm_degree_of_two_ne_zero (h2 : (2:K)≠0) (f : W.CoordinateRing) (d : ℕ) :
    HasPoleAtMost W h₁ h₂ h₃ f d ↔ (Algebra.norm K[X] f).degree ≤ (d:WithBot ℕ) := by
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  rw [CoordinateRing.degree_norm_smul_basis,max_le_iff]
  have even : HasPoleAtMost W h₁ h₂ h₃ (p • (1:W.CoordinateRing)) d ↔ 2 • p.degree ≤ (d:WithBot ℕ) := by
    by_cases hp : p=0
    · subst p
      simp [HasPoleAtMost,PoleTest.poleAtMost_zero]
    · rw [poleBound_even_iff W h₁ h₂ h₃ hp,degree_eq_natDegree hp,two_nsmul,two_mul]
      norm_cast
  have odd : HasPoleAtMost W h₁ h₂ h₃ (q • CoordinateRing.mk W Y) d ↔
      2 • q.degree+3 ≤ (d:WithBot ℕ) := by
    by_cases hq : q=0
    · subst q
      simp [HasPoleAtMost,PoleTest.poleAtMost_zero]
    · rw [poleBound_pure_iff W h₁ h₂ h₃ hq,degree_eq_natDegree hq,two_nsmul,two_mul]
      norm_cast
      omega
  rw [← even,← odd]
  constructor
  · intro h
    obtain ⟨he,ho⟩ := split_parts W h₁ h₃ h2 p q
    exact ⟨he ▸ evenPart_pole_bound W h₁ h₂ h₃ _ d h,
      ho ▸ oddPart_pole_bound W h₁ h₂ h₃ _ d h⟩
  · exact fun ⟨he,ho⟩ => add_bounds W h₁ h₂ h₃ d he ho

theorem pole_iff_norm_degree {K : Type*} [Field K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (f : W.CoordinateRing) (d : ℕ) :
    HasPoleAtMost W h₁ h₂ h₃ f d ↔ (Algebra.norm K[X] f).degree ≤ (d:WithBot ℕ) :=
  pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ (by norm_num) f d
end OrbitSeven
