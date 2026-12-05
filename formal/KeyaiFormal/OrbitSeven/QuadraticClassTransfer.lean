import KeyaiFormal.ProofsWT
import KeyaiFormal.OrbitSeven.IntervalParameterBounds

noncomputable section
namespace OrbitSeven.SignedObservation
open Finset KeyaiFormal

/-- The input omits the identity. Every group frequency, including the
trivial one, has its own explicit bound. -/
def SignedMomentTransfer : Prop :=
  ∀ {n : ℕ} [NeZero n], Odd n → ∀ (f : ZMod n → ℂ) (C : ℝ), 0≤C →
    (∀ j : ZMod n, ‖∑ k ∈ univ.erase (0 : ZMod n), f k * ZMod.stdAddChar (j*k)‖ ≤ C) →
    ‖∑ k ∈ univ.erase (0 : ZMod n), f k * sigmaC k‖ ≤ C*(2+Real.log n)

theorem signed_moment : SignedMomentTransfer := by
  intro n _ hn f C hc h
  let T (j : ZMod n) := ∑ k ∈ univ.erase (0 : ZMod n), f k * ZMod.stdAddChar (j*k)
  have expn : (∑ k ∈ univ.erase (0 : ZMod n), f k * sigmaC k) =
      ∑ j : ZMod n, ft sigmaC j * T j := by
    simp only [T,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    rw [ProofsC44.inversion sigmaC k,Finset.mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [expn]
  calc
    _ ≤ ∑ j : ZMod n, ‖ft sigmaC j‖*C :=
      (norm_sum_le _ _).trans (sum_le_sum (fun j _ => by rw [norm_mul]; gcongr; exact h j))
    _ = (∑ j : ZMod n, ‖ft sigmaC j‖)*C := by rw [sum_mul]
    _ ≤ _ := by rw [mul_comm C]; gcongr; exact ProofsWT.sum_ft_sigma_le hn

/-- The numerical excess bound for a binary signed observation when the
absolute moment bound is 4√p. -/
def SquareClassParameters : Prop :=
  2*Real.sqrt IntervalParameters.p*(2+Real.log StandardOrder.n) /
    ((StandardOrder.n:ℝ)-1) < 1/(2:ℝ)^119

theorem square_class_parameters : SquareClassParameters := by
  unfold SquareClassParameters
  let p := IntervalParameters.p
  let n := StandardOrder.n
  change 2*Real.sqrt p*(2+Real.log n) / ((n:ℝ)-1) < 1/(2:ℝ)^119
  have den : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by decide))
  have ln := Real.log_le_log (by exact_mod_cast (show 0<n by decide) : (0:ℝ)<n)
    (by exact_mod_cast (show n≤2^256 by decide) : (n:ℝ)≤(2:ℝ)^256)
  rw [Real.log_pow] at ln
  norm_num1 at ln
  have L : Real.log n < 178 := by linarith [Real.log_two_lt_d9]
  have s : Real.sqrt p ≤ (2:ℝ)^128 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast (show p≤(2^128)^2 by decide)⟩
  have e : 2*Real.sqrt p*(2+Real.log n) ≤ 2*(2:ℝ)^128*180 := by
    gcongr
    linarith
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right e den.le)
  apply (div_lt_div_iff₀ den (by positivity)).2
  norm_num [n,StandardOrder.n]

end OrbitSeven.SignedObservation
