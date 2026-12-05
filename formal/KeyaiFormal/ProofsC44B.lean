import KeyaiFormal.StatementsC44B
import KeyaiFormal.ProofsC44L
import KeyaiFormal.ProofsC44d

/-! Bounds on the average of a product of signs in a prime residue field. -/

namespace KeyaiFormal.ProofsC44B

open Finset KeyaiFormal

theorem jBalanceBound : KeyaiFormal.JBalanceBound := by
  intro n _ _ hn2 lam hlam B hB h3
  have h0 : (0 : ZMod n) ∉ GammaJ lam B :=
    KeyaiFormal.ProofsC44d.zeroNotInGammaJ n hn2 lam hlam B h3
  have hBn : 2 * B + 1 ≤ n := by nlinarith
  have hmass := KeyaiFormal.ProofsC44L.jConcentrationExplicit n hn2 lam hlam B hB hBn
  have hmem : (0 : ZMod n) ∈ (univ \ GammaJ lam B) := by simp [h0]
  calc ‖ft (JC lam) 0‖ ^ 2
      ≤ ∑ γ ∈ (univ \ GammaJ lam B), ‖ft (JC lam) γ‖ ^ 2 :=
        single_le_sum (f := fun γ => ‖ft (JC lam) γ‖ ^ 2) (fun _ _ => by positivity) hmem
    _ ≤ (3 + Real.log (2 * (B : ℝ) + 1)) ^ 2 / (B : ℝ) := hmass

end KeyaiFormal.ProofsC44B
