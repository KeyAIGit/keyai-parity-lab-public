import Mathlib
import KeyaiFormal.StatementsD531
import KeyaiFormal.ProofsC44
import KeyaiFormal.ProofsC44G1
/-! Dilation of the discrete Fourier transform and a Parseval cardinality bound. -/

namespace KeyaiFormal.ProofsD531

open KeyaiFormal Finset

theorem dilation : KeyaiFormal.Dilation := by
  intro n _ _ f k hk β
  rw [ProofsC44G1.ft_comp_mul f k hk β, mul_comm]
theorem heavySetCard : KeyaiFormal.HeavySetCard := by
  intro n _ f τ
  set S := univ.filter (fun β : ZMod n => τ ≤ ‖ft f β‖ ^ 2) with hS
  calc τ * (S.card : ℝ) = ∑ _β ∈ S, τ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ β ∈ S, ‖ft f β‖ ^ 2 := sum_le_sum fun β hβ => (mem_filter.1 hβ).2
    _ ≤ ∑ β, ‖ft f β‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = (1 / (n : ℝ)) * ∑ x, ‖f x‖ ^ 2 := ProofsC44.parseval f
end KeyaiFormal.ProofsD531
