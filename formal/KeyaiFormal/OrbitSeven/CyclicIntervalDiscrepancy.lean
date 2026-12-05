import KeyaiFormal.OrbitSeven.RectangleFourierTransfer
import KeyaiFormal.OrbitSeven.IntervalFourierMass

noncomputable section
namespace OrbitSeven.IntervalDiscrepancy
open Finset KeyaiFormal IntervalFourier RectangleTransfer
variable {n p : ℕ} [NeZero n] [NeZero p]

/-- One interval of arbitrary length and starting point. The mixed
character bound is supplied for every nonzero field frequency. -/
theorem single_interval (hn : Odd n) (Y : ZMod n → ZMod p) (a : ZMod p)
    (s : ℕ) (hs : s≤p) (C : ℝ) (hc : 0≤C)
    (cancel : ∀ t : ZMod p, t≠0 → ∀ j, ‖twistedSum Y t j‖≤C) :
    ‖∑ k ∈ univ.erase (0 : ZMod n), indicator p a s (Y k)*sigmaC k‖ ≤
      C*(1+Real.log p)*(2+Real.log n) := by
  have h := ProofsWT.weilTransfer n p Y (indicator p a s) sigmaC C cancel
  rw [ProofsWT.sum_sigma_erase hn,norm_zero,mul_zero,zero_add] at h
  apply h.trans
  gcongr
  · exact ft_nonzero_mass_le p a s hs
  · exact ProofsWT.sum_ft_sigma_le hn

/-- Joint membership in a Cartesian rectangle on two residue coordinates.
The one missing analytic input for actual curve coordinates is stated here. -/
theorem rectangle (hn : Odd n) (X Y : ZMod n → ZMod p) (a b : ZMod p)
    (s t : ℕ) (hs : s≤p) (ht : t≤p) (C : ℝ) (hc : 0≤C)
    (cancel : ∀ u v : ZMod p, u≠0 ∨ v≠0 → ∀ j, ‖moment X Y u v j‖≤C) :
    ‖∑ k ∈ univ.erase (0 : ZMod n), (indicator p a s (X k)*indicator p b t (Y k))*sigmaC k‖ ≤
      (2+Real.log p)^2*(C*(2+Real.log n)) := by
  have h := rectangle_transfer hn X Y (indicator p a s) (indicator p b t) C hc cancel
  apply h.trans
  rw [pow_two]
  gcongr
  · exact ft_total_mass_le p a s hs
  · exact ft_total_mass_le p b t ht

end OrbitSeven.IntervalDiscrepancy
