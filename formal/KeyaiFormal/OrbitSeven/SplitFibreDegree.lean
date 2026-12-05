import KeyaiFormal.OrbitSeven.UnbalancedRank
import KeyaiFormal.OrbitSeven.SmoothAffineNormality

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic]

/-- On a smooth short model, if all affine poles are rational, the
function-field degree is the maximum of the affine polar and zero lengths.
The affine zeros may have arbitrary residue fields. A contribution at O
is detected by the difference of these two lengths. -/
theorem rank_eq_max_of_split_poles
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (F : W.FunctionField)
    (ht : Transcendental K F) {ι : Type*} [Fintype ι] (b : ι → W.Point)
    (bi : Function.Injective b) (bz : ∀ i,b i≠0) (w : ι → ℕ)
    (den : denominatorIdeal W F = ∏ i,(pointIntegralIdeal W (b i))^(w i)) :
    Module.rank (IntermediateField.adjoin K {F}) W.FunctionField =
      ((max (polarLength W F) (polarLength W F⁻¹) : ℕ): Cardinal) := by
  letI := QuadraticNormality.smooth_affine_normal W h₁ h₂ h₃
  apply le_antisymm (weighted_rank_bound W h₁ h₂ h₃ F ht b bi bz w den)
  rcases le_total (polarLength W F) (polarLength W F⁻¹) with hl | hl
  · rw [max_eq_right hl,←adjoin_inv_eq F]
    exact affine_length_le_rank_of_normal W F⁻¹
  · rw [max_eq_left hl]
    exact affine_length_le_rank_of_normal W F

end OrbitSeven.PrescribedDivisors
