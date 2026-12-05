import KeyaiFormal.OrbitSeven.StandardOrderConsequences
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OrbitSeven.IntervalParameters
open StandardOrder

/-- Coordinate characteristic from SEC 2 v2, §2.4.1. -/
def p : ℕ := 2^256-2^32-977

private theorem log_limit {z : ℕ} (lo : 0<z) (hi : z≤2^256) : Real.log z < 178 := by
  have h := Real.log_le_log (by exact_mod_cast lo : (0:ℝ)<z)
    (by exact_mod_cast hi : (z:ℝ)≤(2:ℝ)^256)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Real.log_two_lt_d9]

/-- Both bounds use the smaller denominator n−1. Replacing it by n is
valid for the full uniform distribution. No scalar or input point is used. -/
theorem standard_bounds :
    4*Real.sqrt p*(1+Real.log p)*(2+Real.log n) / ((n:ℝ)-1) < 1/(2:ℝ)^111 ∧
    4*Real.sqrt p*(2+Real.log p)^2*(2+Real.log n) / ((n:ℝ)-1) < 1/(2:ℝ)^103 := by
  have lp := log_limit (show 0<p by decide) (show p≤2^256 by decide)
  have ln := log_limit (show 0<n by decide) (show n≤2^256 by decide)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by decide)
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by decide)
  have den : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by decide))
  have s : Real.sqrt p ≤ (2:ℝ)^128 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast (show p≤(2^128)^2 by decide)⟩
  have nonp := Real.log_nonneg p1
  have nonn := Real.log_nonneg n1
  have e : 4*Real.sqrt p*(1+Real.log p)*(2+Real.log n) ≤ 4*(2:ℝ)^128*179*180 := by gcongr <;> linarith
  have r : 4*Real.sqrt p*(2+Real.log p)^2*(2+Real.log n) ≤ 4*(2:ℝ)^128*180^2*180 := by gcongr <;> linarith
  constructor
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right e den.le)
    apply (div_lt_div_iff₀ den (by positivity)).2
    norm_num [StandardOrder.n]
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_right r den.le)
    apply (div_lt_div_iff₀ den (by positivity)).2
    norm_num [StandardOrder.n]

end OrbitSeven.IntervalParameters
