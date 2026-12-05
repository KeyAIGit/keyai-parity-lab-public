import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic

/- Pullback by (x,y) ↦ (x,-y) and the odd part of the one-point filtration.
   The index is the degree of the intrinsic norm in the affine coordinate ring. -/
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate

namespace OrbitSeven

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)

def reflectY (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    W.CoordinateRing →ₐ[K[X]] W.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.polynomial (Algebra.ofId _ _)
    (-AdjoinRoot.root W.polynomial) (by
      change eval₂ (AdjoinRoot.of W.polynomial) (-AdjoinRoot.root W.polynomial) W.polynomial = 0
      rw [show W.polynomial = Y^2 - C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆) from
        by simp [Affine.polynomial,h₁,h₃]] at *
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,neg_sq]
      exact (by
        let g : K[X][Y] := Y^2 - C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)
        have h := AdjoinRoot.eval₂_root g
        change eval₂ _ _ (Y^2 - C _) = 0 at h
        simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] using h))

@[simp] theorem reflectY_ordinate (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    reflectY W h₁ h₃ (CoordinateRing.mk W Y) = -CoordinateRing.mk W Y := by
  change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.root _) = _
  rw [AdjoinRoot.liftAlgHom_root]
  rfl

theorem reflectY_on_basis (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (p q : K[X]) :
    reflectY W h₁ h₃ (p • (1 : W.CoordinateRing) + q • CoordinateRing.mk W Y) =
      p • (1 : W.CoordinateRing) - q • CoordinateRing.mk W Y := by
  rw [map_add, map_smul, map_smul, map_one, reflectY_ordinate, smul_neg,
    sub_eq_add_neg]

theorem odd_iff_pure_ordinate [CharZero K] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (f : W.CoordinateRing) :
    reflectY W h₁ h₃ f = -f ↔ ∃ q : K[X], f = q • CoordinateRing.mk W Y := by
  constructor
  · obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    intro h
    rw [reflectY_on_basis] at h
    have hp : (p+p) • (1 : W.CoordinateRing) + (0 : K[X]) • CoordinateRing.mk W Y = 0 := by
      simp only [add_smul, zero_smul, add_zero]
      linear_combination (norm := abel) h
    have hp' := (CoordinateRing.smul_basis_eq_zero hp).1
    have : p = 0 := by
      have htwice : (2 : K[X]) * p = 0 := by simpa [two_mul] using hp'
      exact (mul_eq_zero.mp htwice).resolve_left (by norm_num)
    exact ⟨q, by simp [this]⟩
  · rintro ⟨q,rfl⟩
    rw [map_smul, reflectY_ordinate, smul_neg]

private theorem norm_degree_pure (q : K[X]) :
    (Algebra.norm K[X] (q • CoordinateRing.mk W Y)).degree = q.degree + q.degree + 3 := by
  have h := CoordinateRing.degree_norm_smul_basis (W' := W) (0 : K[X]) q
  simpa [two_nsmul, two_mul] using h

theorem odd_norm_degree_le_six_iff [CharZero K] (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (f : W.CoordinateRing) :
    (reflectY W h₁ h₃ f = -f ∧ (Algebra.norm K[X] f).degree ≤ 6) ↔
      ∃ a b : K, f = (C a * X + C b) • CoordinateRing.mk W Y := by
  constructor
  · rintro ⟨ho, hd⟩
    obtain ⟨q,rfl⟩ := (odd_iff_pure_ordinate W h₁ h₃ _).mp ho
    rw [norm_degree_pure] at hd
    have hq : q.natDegree ≤ 1 := by
      by_cases hz : q = 0
      · simp [hz]
      rw [degree_eq_natDegree hz] at hd
      norm_cast at hd
      omega
    obtain ⟨a,b,hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hq
    exact ⟨a,b, by rw [hab]⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨(odd_iff_pure_ordinate W h₁ h₃ _).mpr ⟨_,rfl⟩, ?_⟩
    rw [norm_degree_pure]
    have hl : (C a * X + C b).degree ≤ 1 := Polynomial.degree_linear_le
    calc
      _ ≤ (1 : WithBot ℕ) + 1 + 3 := by gcongr
      _ ≤ 6 := by decide

end OrbitSeven
