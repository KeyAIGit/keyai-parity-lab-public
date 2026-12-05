import KeyaiFormal.OrbitSeven.DigitParameterBounds

namespace OrbitSeven.WindowMassNumbers
open IntervalParameters StandardOrder

/-- The full-period Fourier factors used in the written two-window
corollaries. Both moduli in these inequalities are the standard literals. -/
theorem window_bounds :
    let base := 4*Real.sqrt p*(2+Real.log n)/((n:ℝ)-1)
    let A := 8*(2+Real.log p)
    let B := 8*(2+Real.log ((2:ℝ)^224))
    let C := 8*(2+Real.log ((2:ℝ)^192))
    base * A^2 * B^2 * (2:ℝ)^31 < 1/(2:ℝ)^45 ∧
    base * A^2 * (2:ℝ)^63 < 1/(2:ℝ)^34 ∧
    base * A * C * (2:ℝ)^31 < 1/(2:ℝ)^66 := by
  have den : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by decide))
  have sqrt_bound : Real.sqrt p≤(2:ℝ)^128 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (show p≤(2^128)^2 by decide)⟩
  have log_cap (z : ℕ) (lo : 1≤z) (hi : z≤2^256) : 0≤Real.log z ∧ Real.log z<178 := by
    have cap := Real.log_le_log (by exact_mod_cast (show 0<z by omega) : (0:ℝ)<z)
      (by exact_mod_cast hi : (z:ℝ)≤(2:ℝ)^256)
    rw [Real.log_pow] at cap
    norm_num1 at cap
    exact ⟨Real.log_nonneg (by exact_mod_cast lo),by linarith [Real.log_two_lt_d9]⟩
  have ⟨lp,up⟩ := log_cap p (by decide) (by decide)
  have ⟨ln,un⟩ := log_cap n (by decide) (by decide)
  have A : 8*(2+Real.log p) ≤ 1440 := by linarith
  have B : 8*(2+Real.log ((2:ℝ)^224)) ≤ 1264 := by rw [Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  have C : 8*(2+Real.log ((2:ℝ)^192)) ≤ 1088 := by rw [Real.log_pow]; norm_num1; linarith [Real.log_two_lt_d9]
  have base : 4*Real.sqrt p*(2+Real.log n)/((n:ℝ)-1) ≤ 4*(2:ℝ)^128*180/((n:ℝ)-1) := by
    apply div_le_div_of_nonneg_right _ den.le
    gcongr
    linarith
  dsimp only
  constructor
  · calc
      _ ≤ (4*(2:ℝ)^128*180/((n:ℝ)-1))*1440^2*1264^2*2^31 := by gcongr
      _ < _ := by norm_num [n]
  constructor
  · calc
      _ ≤ (4*(2:ℝ)^128*180/((n:ℝ)-1))*1440^2*2^63 := by gcongr
      _ < _ := by norm_num [n]
  · calc
      _ ≤ (4*(2:ℝ)^128*180/((n:ℝ)-1))*1440*1088*2^31 := by gcongr
      _ < _ := by norm_num [n]

end OrbitSeven.WindowMassNumbers
