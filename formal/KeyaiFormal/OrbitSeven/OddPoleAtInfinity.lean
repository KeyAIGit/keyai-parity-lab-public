import KeyaiFormal.OrbitSeven.Overlap
import KeyaiFormal.OrbitSeven.ParameterRegular
import KeyaiFormal.OrbitSeven.PoleTest
import KeyaiFormal.OrbitSeven.AffineRegular

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
open OrbitSeven.InfinityChart
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- After restriction to the punctured chart, t^d times the function extends to O. -/
def HasPoleAtMost (f : W.CoordinateRing) (d : ℕ) : Prop :=
  PoleTest.PoleAtMost (param W.a₄ W.a₆) d (restrictAffine W h₁ h₂ h₃ f)

private theorem param_nonunit (a b : K) : ¬ IsUnit (param a b) := by
  apply (IsLocalRing.mem_maximalIdeal (param a b)).mp
  rw [maximalIdeal_generated_by_parameter]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem scaled_pure (a b : K) (q : K[X]) :
    (T a b)^(3+2*q.natDegree) * (q.eval₂ (coeffMap a b) (xAffine a b) * yAffine a b) =
      incl a b (normalized a b q) := by
  rw [mul_comm (q.eval₂ _ _), ← mul_assoc]
  exact normalized_identity a b q (incl a b) (xAffine a b) (yAffine a b)
    (scaled_x a b) (scaled_y a b)

theorem poleBound_pure_iff {q : K[X]} (hq : q ≠ 0) (d : ℕ) :
    HasPoleAtMost W h₁ h₂ h₃ (q • CoordinateRing.mk W Y) d ↔ 3+2*q.natDegree ≤ d := by
  rw [HasPoleAtMost,restrict_pure]
  refine PoleTest.poleAtMost_iff_of_clears_to_unit
    (R := Germ W.a₄ W.a₆) (t := param W.a₄ W.a₆) (N := 3+2*q.natDegree)
    (f := q.eval₂ (coeffMap W.a₄ W.a₆) (xAffine W.a₄ W.a₆) * yAffine W.a₄ W.a₆)
    (v := normalized W.a₄ W.a₆ q) ?_ ?_ ?_ ?_ d
  · exact parameter_regular W.a₄ W.a₆
  · exact param_nonunit W.a₄ W.a₆
  · exact normalized_isUnit W.a₄ W.a₆ hq
  · exact scaled_pure W.a₄ W.a₆ q

theorem odd_pole_le_six_iff [CharZero K] (f : W.CoordinateRing) :
    (reflectY W h₁ h₃ f = -f ∧ HasPoleAtMost W h₁ h₂ h₃ f 6) ↔
    ∃ a b : K, f = (C a*X+C b) • CoordinateRing.mk W Y := by
  constructor
  · rintro ⟨ho, hd⟩
    obtain ⟨q,rfl⟩ := (odd_iff_pure_ordinate W h₁ h₃ _).mp ho
    have hdeg : q.natDegree ≤ 1 := by
      by_cases hz : q = 0
      · simp [hz]
      have h := (poleBound_pure_iff W h₁ h₂ h₃ hz 6).mp hd
      omega
    obtain ⟨a,b,h⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
    exact ⟨a,b,by rw [h]⟩
  · rintro ⟨a,b,rfl⟩
    let q : K[X] := C a * X + C b
    refine ⟨(odd_iff_pure_ordinate W h₁ h₃ _).mpr ⟨q,rfl⟩, ?_⟩
    change HasPoleAtMost W h₁ h₂ h₃ (q • CoordinateRing.mk W Y) 6
    by_cases hz : q=0
    · rw [hz,zero_smul]
      unfold HasPoleAtMost
      rw [map_zero]
      exact PoleTest.poleAtMost_zero _ _
    apply (poleBound_pure_iff W h₁ h₂ h₃ hz 6).mpr
    have hl : q.natDegree ≤ 1 := by
      have h : q.degree ≤ 1 := Polynomial.degree_linear_le
      rw [degree_eq_natDegree hz] at h
      exact_mod_cast h
    omega

/-- Oddness of the affine representative and extension to O are combined with regularity
    at all closed affine points. The representative is unique by fraction-ring injectivity. -/
theorem rational_odd_pole_le_six_iff [CharZero K] (F : W.FunctionField) :
    (RegularOnAffineChart W F ∧ ∀ f : W.CoordinateRing, algebraMap _ _ f = F →
        reflectY W h₁ h₃ f = -f ∧ HasPoleAtMost W h₁ h₂ h₃ f 6) ↔
    ∃ a b : K, algebraMap W.CoordinateRing W.FunctionField
      ((C a*X+C b) • CoordinateRing.mk W Y) = F := by
  constructor
  · rintro ⟨hr, h⟩
    obtain ⟨f,hf⟩ := (regularOnAffineChart_iff W F).mp hr
    obtain ⟨a,b,hab⟩ := (odd_pole_le_six_iff W h₁ h₂ h₃ f).mp (h f hf)
    exact ⟨a,b, hab ▸ hf⟩
  · rintro ⟨a,b,rfl⟩
    refine ⟨(regularOnAffineChart_iff W _).mpr ⟨_,rfl⟩, ?_⟩
    intro f hf
    apply (odd_pole_le_six_iff W h₁ h₂ h₃ f).mpr
    exact ⟨a,b,IsFractionRing.injective W.CoordinateRing W.FunctionField hf⟩

end OrbitSeven
