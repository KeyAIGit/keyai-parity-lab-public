import KeyaiFormal.OrbitSeven.InfinityUnit

/-! Exact regularity at infinity for an arbitrary affine fraction. -/
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OrbitSeven.InfinityChart
namespace OrbitSeven
variable {K : Type*} [Field K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- If an affine numerator is a regular germ times its denominator near O,
its norm degree is at most that of the denominator. The zero numerator is valid. -/
theorem infinity_ratio_degree_le {f g : W.CoordinateRing} (hg : g≠0)
    (hu : ∃ u : Germ W.a₄ W.a₆, incl _ _ u * restrictAffine W h₁ h₂ h₃ g =
      restrictAffine W h₁ h₂ h₃ f) :
    (Algebra.norm K[X] f).natDegree ≤ (Algebra.norm K[X] g).natDegree := by
  classical
  by_cases hf : f=0
  · have h0 := (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr hf
    rw [h0,natDegree_zero]
    exact Nat.zero_le _
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := infinity_scaled_unit W h₁ h₂ h₃ hg
  let d := (Algebra.norm K[X] g).natDegree
  have hh : HasPoleAtMost W h₁ h₂ h₃ f d := by
    refine ⟨u*v,?_⟩
    rw [map_mul,hv,← hu]
    ring
  have e := (pole_iff_norm_degree W h₁ h₂ h₃ f d).mp hh
  have hn := (Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr hf
  rw [degree_eq_natDegree hn] at e
  exact WithBot.coe_le_coe.mp e

/-- For a reduced or unreduced affine presentation, absence of a pole at
infinity is exactly the comparison of the two polynomial norm degrees. -/
theorem infinity_ratio_iff_degree_le {f g : W.CoordinateRing} (hg : g≠0) :
    (∃ u : Germ W.a₄ W.a₆, incl _ _ u * restrictAffine W h₁ h₂ h₃ g =
      restrictAffine W h₁ h₂ h₃ f) ↔
    (Algebra.norm K[X] f).natDegree ≤ (Algebra.norm K[X] g).natDegree := by
  refine ⟨infinity_ratio_degree_le W h₁ h₂ h₃ hg,?_⟩
  intro h
  obtain ⟨u,he,_⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ hg h
  exact ⟨u,he⟩

end OrbitSeven
