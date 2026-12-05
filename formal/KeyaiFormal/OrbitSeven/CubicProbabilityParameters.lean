import KeyaiFormal.OrbitSeven.IntervalParameterBounds

/-! Exact inequalities for one choice of integer parameters. -/
namespace OrbitSeven.CubicProbabilityParameters
open StandardOrder

def B : ℕ := 2^126

theorem integer_bounds : 1<n ∧ 1≤B ∧ 3*(2*B+1)^2<n := by decide

/-- Exact square root of the chosen width. -/
theorem sqrt_B : Real.sqrt (B:ℝ)=(2:ℝ)^63 := by
  have eq : (B:ℝ) = ((2:ℝ)^63)^2 := by norm_num [B]
  rw [eq,Real.sqrt_sq (by positivity)]

/-- Numerical bound from monotonicity of log and an explicit proved upper
bound for log 2. The logarithm is the natural logarithm. -/
theorem probability_factor_lt :
    (3+Real.log (2*(B:ℝ)+1))/(4*Real.sqrt (B:ℝ)) < 1/(2:ℝ)^58 := by
  have lo : 0<2*(B:ℝ)+1 := by positivity
  have cap : 2*(B:ℝ)+1 ≤ (2:ℝ)^128 := by norm_num [B]
  have logBound := Real.log_le_log lo cap
  rw [Real.log_pow] at logBound
  norm_num1 at logBound
  have small : Real.log (2*(B:ℝ)+1)<89 := by linarith [Real.log_two_lt_d9]
  rw [sqrt_B]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  norm_num1
  linarith

/-- All conditions in a single certificate, with the interval size first
formed in the naturals and then embedded in the reals. -/
theorem standard_parameters :
    1<StandardOrder.n ∧ 1≤B ∧ 3*(2*B+1)^2<StandardOrder.n ∧
    (3+Real.log ((2*B+1 : ℕ):ℝ))/(4*Real.sqrt (B:ℝ)) < 1/(2:ℝ)^58 := by
  refine ⟨integer_bounds.1,integer_bounds.2.1,integer_bounds.2.2,?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using probability_factor_lt

end OrbitSeven.CubicProbabilityParameters
