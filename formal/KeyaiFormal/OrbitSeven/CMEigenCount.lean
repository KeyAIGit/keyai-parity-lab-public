import KeyaiFormal.OrbitSeven.CMRootCount
import KeyaiFormal.OrbitSeven.CMExceptional
import KeyaiFormal.OrbitSeven.CubeRotation
import KeyaiFormal.OrbitSeven.GeneratorOrbit

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
variable (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
include h₁ h₂ h₃ h₄ in
theorem cm_constant_ne_zero : W.a₆ ≠ 0 := by
  letI : W.IsShortNF := ⟨h₁,h₂,h₃⟩
  intro hb
  exact W.isUnit_Δ.ne_zero (by simp [h₄,hb])

omit [DecidableEq K] [IsAlgClosed K] [CharZero K] in
include h₁ h₂ h₃ h₄ in
private theorem pair_nonsingular {z : K} {v : K×K} (hv : v ∈ rotationPairs W.a₆ z) :
    W.Nonsingular v.1 v.2 := by
  apply W.equation_iff_nonsingular.mp
  rw [W.equation_iff]
  simpa [h₁,h₂,h₃,h₄] using hv.2

/-- For either primitive cube root the six solutions of the cubic/square system
    are exactly the nonidentity points where the geometric rotation acts by doubling. -/
theorem six_rotation_eigenpoints (z : K) (hz : z^2+z+1=0) (hz3 : z^3=1) :
    (doublingEigenpoints (cubeRotation W h₁ h₂ h₃ h₄ z hz3).toAddMonoidHom).ncard = 6 := by
  let ρ := cubeRotation W h₁ h₂ h₃ h₄ z hz3
  let point (v : K×K) (h : v ∈ rotationPairs W.a₆ z) : W.Point :=
    Point.some _ _ (pair_nonsingular W h₁ h₂ h₃ h₄ h)
  have hb := cm_constant_ne_zero W h₁ h₂ h₃ h₄
  rw [← rotationPairs_card W.a₆ z hb hz]
  symm
  apply Set.ncard_congr point
  · intro v hv
    refine ⟨Point.some_ne_zero _, ?_⟩
    change ρ (point v hv) = 2 • point v hv
    dsimp only [ρ,point]
    rw [cubeRotation_some]
    exact ((cm_double_iff W h₁ h₂ h₃ h₄ hz (cm_witness_nonzero hz hb hv.2 hv.1).2 _ _).mpr hv.1).symm
  · rintro ⟨x,y⟩ ⟨u,v⟩ hx hu h
    exact Prod.ext (Point.some.inj h).1 (Point.some.inj h).2
  · rintro (_ | ⟨x,y,p⟩) h
    · exact (h.1 rfl).elim
    · have he : cubeRotation W h₁ h₂ h₃ h₄ z hz3 (.some x y p) = 2 • Point.some x y p := h.2
      rw [cubeRotation_some] at he
      have hy : y ≠ 0 := by
        rintro rfl
        have hv : (0:K) = W.negY x 0 := by simp [negY,h₁,h₃]
        rw [two_nsmul,Point.add_self_of_Y_eq hv] at he
        exact Point.some_ne_zero _ he
      have hE : y^2=x^3+W.a₆ := by simpa [equation_iff,h₁,h₂,h₃,h₄] using p.1
      have hc := (cm_double_iff W h₁ h₂ h₃ h₄ hz hy p _).mp he.symm
      exact ⟨(x,y),⟨hc,hE⟩,rfl⟩

end OrbitSeven
