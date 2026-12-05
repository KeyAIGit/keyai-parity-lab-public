import KeyaiFormal.OrbitSeven.OddProjection

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OrbitSeven.InfinityChart
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

private theorem pole_mul_scaled_unit {R : Type*} [CommRing R] (t : R)
    (x y : Localization.Away t) (u : Rˣ) (N : ℕ)
    (hu : algebraMap R _ t ^ N * y = algebraMap R _ (u:R)) (d : ℕ) :
    PoleTest.PoleAtMost t d x ↔ PoleTest.PoleAtMost t (d+N) (x*y) := by
  let i := algebraMap R (Localization.Away t)
  change i t ^ N * y = i u at hu
  have eq : i t ^ (d+N) * (x*y) = i u * (i t ^ d * x) := by
    rw [pow_add,← hu]; ring
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨(u:R)*g,by rw [eq, map_mul, hg]⟩
  · rintro ⟨g,hg⟩
    refine ⟨(↑u⁻¹:R)*g,?_⟩
    change i _ = i t ^ d * x
    rw [map_mul,hg,eq,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

/-- A nonzero polynomial in x has pole order exactly twice its degree. -/
theorem poleBound_even_iff {q : K[X]} (hq : q ≠ 0) (d : ℕ) :
    HasPoleAtMost W h₁ h₂ h₃ (q • (1 : W.CoordinateRing)) d ↔ 2*q.natDegree ≤ d := by
  let j := restrictAffine W h₁ h₂ h₃
  have eq : j ((q • (1 : W.CoordinateRing)) * CoordinateRing.mk W Y) =
      j (q • CoordinateRing.mk W Y) := by rw [smul_mul_assoc,one_mul]
  have yy : j (CoordinateRing.mk W Y) = yAffine W.a₄ W.a₆ := by
    simp only [j, restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_X]
  let a := W.a₄
  let b := W.a₆
  have step := pole_mul_scaled_unit (param a b) (j (q • (1 : W.CoordinateRing)))
    (yAffine a b) (factor_isUnit a b).unit 3 (scaled_y a b) d
  rw [← yy,← map_mul,eq] at step
  exact step.trans ((poleBound_pure_iff W h₁ h₂ h₃ hq (d+3)).trans (by omega))

/-- Project onto the part unchanged by the involution. -/
def evenPart (f : W.CoordinateRing) : W.CoordinateRing :=
  C ((2 : K)⁻¹) • (f + reflectY W h₁ h₃ f)

private theorem restrict_constant (c : K) (f : W.CoordinateRing) :
    restrictAffine W h₁ h₂ h₃ (C c • f) =
    coeffMap W.a₄ W.a₆ c * restrictAffine W h₁ h₂ h₃ f := by
  rw [CoordinateRing.smul,map_mul]
  congr 1
  simp only [restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,coe_eval₂RingHom]

theorem evenPart_pole_bound (f : W.CoordinateRing) (d : ℕ) (hf : HasPoleAtMost W h₁ h₂ h₃ f d) :
    HasPoleAtMost W h₁ h₂ h₃ (evenPart W h₁ h₃ f) d := by
  let a := W.a₄
  let b := W.a₆
  let j := restrictAffine W h₁ h₂ h₃
  obtain ⟨g,hg⟩ := hf
  obtain ⟨h,hh⟩ := reflectOutside_preserves_pole a b d (j f) ⟨g,hg⟩
  refine ⟨toGerm a b (MvPolynomial.C (2:K)⁻¹) * (g+h), ?_⟩
  rw [evenPart, restrict_constant, map_add (restrictAffine W h₁ h₂ h₃), restrict_reflection]
  rw [map_mul, map_add, hg, hh]
  change coeffMap a b (2:K)⁻¹ * (T a b ^ d * j f + T a b ^ d * reflectOutside a b (j f)) = _
  ring

end OrbitSeven
