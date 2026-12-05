import KeyaiFormal.OrbitSeven.IntervalParameterBounds

/-! Numerical consequences for the one-coordinate and two-coordinate
Fourier bounds, with the two-coordinate factor of two retained. -/
namespace OrbitSeven.DigitParameters
open StandardOrder IntervalParameters

private theorem log_factor {N : ℕ} (lo : 1≤N) (hi : N≤2^256) :
    0 ≤ 2+Real.log N ∧ 2+Real.log N ≤ 180 := by
  have r : (1:ℝ) ≤ N := by exact_mod_cast lo
  have le := Real.log_le_log (zero_lt_one.trans_le r) (by exact_mod_cast hi : (N:ℝ)≤(2:ℝ)^256)
  rw [Real.log_pow] at le
  norm_num1 at le
  constructor <;> linarith [Real.log_nonneg r,Real.log_two_lt_d9]

/-- Uniform in the integer period, with no primality constraint on T. -/
theorem standard_digit_bounds (T : ℕ) (lo : 1≤T) (hi : T≤2^256) :
    let L := 8*(2+Real.log p)*(2+Real.log T)
    4*Real.sqrt p*(2+Real.log n)*L/((n:ℝ)-1) < 1/(2:ℝ)^100 ∧
    2*4*Real.sqrt p*(2+Real.log n)*L^2/((n:ℝ)-1) < 1/(2:ℝ)^81 := by
  let L := 8*(2+Real.log p)*(2+Real.log T)
  have ⟨p0,pb⟩ := log_factor (show 1≤p by decide) (show p≤2^256 by decide)
  have ⟨n0,nb⟩ := log_factor (show 1≤n by decide) (show n≤2^256 by decide)
  have ⟨t0,tb⟩ := log_factor lo hi
  have L0 : 0≤L := mul_nonneg (mul_nonneg (by norm_num) p0) t0
  have Lmax : L≤259200 := by
    calc L ≤ (8*180)*180 := mul_le_mul (mul_le_mul_of_nonneg_left pb (by norm_num)) tb t0 (by norm_num)
         _ = _ := by norm_num
  have sqrt_bound : Real.sqrt p≤(2:ℝ)^128 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast (show p≤(2^128)^2 by decide)⟩
  have den : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by decide))
  change 4*Real.sqrt p*(2+Real.log n)*L/((n:ℝ)-1) < _ ∧
    2*4*Real.sqrt p*(2+Real.log n)*L^2/((n:ℝ)-1) < _
  constructor
  · calc
      _ ≤ 4*(2:ℝ)^128*180*259200/((n:ℝ)-1) := by gcongr
      _ < _ := by apply (div_lt_div_iff₀ den (by positivity)).mpr; norm_num [StandardOrder.n]
  · calc
      _ ≤ 2*4*(2:ℝ)^128*180*259200^2/((n:ℝ)-1) := by gcongr
      _ < _ := by apply (div_lt_div_iff₀ den (by positivity)).mpr; norm_num [StandardOrder.n]

end OrbitSeven.DigitParameters
