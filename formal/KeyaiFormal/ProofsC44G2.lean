import Mathlib
import KeyaiFormal.StatementsC44G
import KeyaiFormal.ProofsC44
import KeyaiFormal.ProofsC44d
import KeyaiFormal.ProofsF1

/-! Quantitative bounds for Fourier truncation of a finite sawtooth sum. -/

namespace KeyaiFormal.ProofsC44G2

open KeyaiFormal Finset

local notation "𝐞" => ZMod.stdAddChar

lemma sq_mul_cos_sq_le_sin_sq {y : ℝ} (h1 : |y| < Real.pi / 2) :
    y ^ 2 * Real.cos y ^ 2 ≤ Real.sin y ^ 2 := by
  have key : ∀ x : ℝ, 0 ≤ x → x < Real.pi / 2 → x ^ 2 * Real.cos x ^ 2 ≤ Real.sin x ^ 2 := by
    intro x h0 hx
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx⟩
    have ht := Real.le_tan h0 hx
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    have hyc : 0 ≤ x * Real.cos x := mul_nonneg h0 hc.le
    have := pow_le_pow_left₀ hyc ht 2
    calc x ^ 2 * Real.cos x ^ 2 = (x * Real.cos x) ^ 2 := by ring
      _ ≤ Real.sin x ^ 2 := this
  rcases abs_choice y with h | h
  · rw [h] at h1
    exact key y (by rw [← h]; exact abs_nonneg y) h1
  · have hy : 0 ≤ -y := by rw [← h]; exact abs_nonneg y
    rw [h] at h1
    have := key (-y) hy h1
    rwa [Real.cos_neg, Real.sin_neg, neg_sq, neg_sq] at this

lemma cot_sq_lower {y : ℝ} (h1 : |y| ≤ Real.pi / 2) :
    (Real.pi ^ 2 - 8 * y ^ 2) * Real.sin y ^ 2 ≤ Real.pi ^ 2 * y ^ 2 * Real.cos y ^ 2 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hpi2a : 8 ≤ Real.pi ^ 2 := by nlinarith
  have hpi2b : Real.pi ^ 2 ≤ 32 / 3 := by nlinarith
  have hy2 : y ^ 2 ≤ Real.pi ^ 2 / 4 := by
    have h0 : 0 ≤ |y| := abs_nonneg y
    have := pow_le_pow_left₀ h0 h1 2
    rw [sq_abs] at this
    nlinarith
  have hsc := Real.sin_sq_add_cos_sq y
  have hS0 : 0 ≤ Real.sin y ^ 2 := sq_nonneg _
  set S := Real.sin y ^ 2 with hS
  have hC : Real.cos y ^ 2 = 1 - S := by linarith
  rw [hC]
  have hu0 : 0 ≤ y ^ 2 := sq_nonneg y
  set u := y ^ 2 with hu

  by_cases hcase : u ≤ 2
  · have hcos : 1 - u / 2 ≤ Real.cos y := by
      have := Real.one_sub_sq_div_two_le_cos (x := y)
      rw [← hu] at this
      exact this
    have hnn : 0 ≤ 1 - u / 2 := by linarith
    have hcsq : (1 - u / 2) ^ 2 ≤ Real.cos y ^ 2 := pow_le_pow_left₀ hnn hcos 2
    have hSle : S ≤ u - u ^ 2 / 4 := by nlinarith
    have hpos : 0 ≤ Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u := by nlinarith
    have h2 : S * (Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u) ≤
        (u - u ^ 2 / 4) * (Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u) :=
      mul_le_mul_of_nonneg_right hSle hpos
    have h3 : (u - u ^ 2 / 4) * (Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u) ≤ Real.pi ^ 2 * u := by
      have e : (u - u ^ 2 / 4) * (Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u) - Real.pi ^ 2 * u
          = u ^ 2 * ((3 / 4 * Real.pi ^ 2 - 8) - (Real.pi ^ 2 - 8) * u / 4) := by ring
      have : u ^ 2 * ((3 / 4 * Real.pi ^ 2 - 8) - (Real.pi ^ 2 - 8) * u / 4) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u)
        nlinarith
      linarith
    nlinarith
  · have hcase := lt_of_not_ge hcase
    have hS1 : S ≤ 1 := by nlinarith [sq_nonneg (Real.cos y)]
    have hpos : 0 ≤ Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u := by nlinarith
    have h2 : S * (Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u) ≤ Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u := by
      nlinarith
    have h3 : Real.pi ^ 2 + (Real.pi ^ 2 - 8) * u ≤ Real.pi ^ 2 * u := by nlinarith
    nlinarith

lemma sub_one_mul_sum_id_pow (z : ℂ) (N : ℕ) :
    (z - 1) * ∑ j ∈ range N, (j : ℂ) * z ^ j
      = ((N : ℂ) - 1) * z ^ N - ∑ j ∈ range N, z ^ j + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    push_cast
    ring

lemma sum_range_id_cast (N : ℕ) : ∑ j ∈ range N, (j : ℂ) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

lemma sum_sq_lin (N : ℕ) (c : ℝ) :
    ∑ j ∈ range N, (2 * (j : ℝ) - c) ^ 2
      = 2 / 3 * N * (N - 1) * (2 * N - 1) - 2 * c * N * (N - 1) + N * c ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

lemma sum_inv_sq_le (K N : ℕ) :
    ∑ i ∈ range N, 1 / ((K : ℝ) + i + 1) ^ 2
      ≤ 1 / ((K : ℝ) + 1 / 2) - 1 / ((K : ℝ) + N + 1 / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have step : 1 / ((K : ℝ) + N + 1) ^ 2
        ≤ 1 / ((K : ℝ) + N + 1 / 2) - 1 / ((K : ℝ) + ((N + 1 : ℕ) : ℝ) + 1 / 2) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_ge (K N : ℕ) :
    1 / ((K : ℝ) + 1) - 1 / ((K : ℝ) + N + 1) ≤ ∑ i ∈ range N, 1 / ((K : ℝ) + i + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have step : 1 / ((K : ℝ) + N + 1) - 1 / ((K : ℝ) + ((N + 1 : ℕ) : ℝ) + 1)
        ≤ 1 / ((K : ℝ) + N + 1) ^ 2 := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma R_le {N K x : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (h : N ≤ x ^ 2 + K * x + K ^ 2) :
    (Real.sqrt (4 * N - 3 * K ^ 2) - K) / 2 ≤ x := by
  have h1 : 4 * N - 3 * K ^ 2 ≤ (2 * x + K) ^ 2 := by nlinarith
  have h2 := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by linarith)] at h2
  linarith

lemma sum_val' {n : ℕ} [NeZero n] {β : Type*} [AddCommMonoid β] (F : ℕ → β) :
    ∑ k : ZMod n, F k.val = ∑ j ∈ range n, F j := by
  refine Finset.sum_nbij (fun k => k.val) (fun a _ => by simpa using ZMod.val_lt a)
    (fun a _ b _ h => ZMod.val_injective n h) ?_ (fun a _ => rfl)
  intro j hj
  refine ⟨(j : ZMod n), by simp, ZMod.val_natCast_of_lt (by simpa using hj)⟩

section Rho

variable {n : ℕ} [NeZero n]

lemma rhoC_natCast (j : ℕ) (hj : j < n) :
    rhoC (j : ZMod n) = (2 * (j : ℂ) - n) / n + if j = 0 then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold rhoC
  have hv : ((j : ZMod n)).val = j := ZMod.val_natCast_of_lt hj
  by_cases h0 : j = 0
  · subst h0
    simp only [Nat.cast_zero, if_true]
    field_simp
    ring
  · have hz : (j : ZMod n) ≠ 0 := by
      intro h
      apply h0
      rw [← hv, h, ZMod.val_zero]
    rw [if_neg hz, if_neg h0, hv, add_zero]

lemma sum_rho_pow (z : ℂ) :
    ∑ k : ZMod n, rhoC k * z ^ k.val
      = 2 / (n : ℂ) * ∑ j ∈ range n, (j : ℂ) * z ^ j - ∑ j ∈ range n, z ^ j + 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : ∑ k : ZMod n, rhoC k * z ^ k.val
      = ∑ j ∈ range n, rhoC (j : ZMod n) * z ^ j := by
    rw [← sum_val' (fun j => rhoC (j : ZMod n) * z ^ j)]
    simp only [ZMod.natCast_zmod_val]
  rw [h1]
  have h2 : ∀ j ∈ range n, rhoC (j : ZMod n) * z ^ j
      = (2 / (n : ℂ) * ((j : ℂ) * z ^ j) - z ^ j) + (if j = 0 then 1 else 0) := by
    intro j hj
    rw [rhoC_natCast j (by simpa using hj)]
    split_ifs with h
    · subst h; field_simp
    · field_simp; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h3 : ∑ j ∈ range n, (if j = 0 then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp [Nat.pos_of_ne_zero (NeZero.ne n)]
  rw [h3]

lemma ft_rho_eq (t : ZMod n) :
    (n : ℂ) * ft (rhoC (n := n)) t = ∑ k : ZMod n, rhoC k * (𝐞 (-t)) ^ k.val := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [ProofsC44.ft_eq]
  have h : ∀ k : ZMod n, 𝐞 (-(t * k)) = (𝐞 (-t)) ^ k.val := by
    intro k
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    congr 1
    ring
  simp_rw [h]
  field_simp

lemma ft_rho_zero : ft (rhoC (n := n)) 0 = 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := ft_rho_eq (n := n) (0 : ZMod n)
  rw [neg_zero, AddChar.map_zero_eq_one, sum_rho_pow] at h
  simp only [one_pow, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [sum_range_id_cast] at h
  have : (n : ℂ) * ft (rhoC (n := n)) 0 = 0 := by
    rw [h]; field_simp; ring
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hn
  · exact h'

lemma ft_rho_mul (t : ZMod n) (ht : t ≠ 0) :
    (n : ℂ) * ft (rhoC (n := n)) t * (𝐞 (-t) - 1) = 𝐞 (-t) + 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  set z := 𝐞 (-t) with hz
  have hzn : z ^ n = 1 := by
    rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hz1 : z ≠ 1 := by
    intro h
    apply ht
    have : 𝐞 (-t) = 𝐞 (0 : ZMod n) := by rw [← hz, h, AddChar.map_zero_eq_one]
    have := ZMod.injective_stdAddChar this
    simpa using this
  have hgeom : ∑ j ∈ range n, z ^ j = 0 := by
    have := geom_sum_mul z n
    rw [hzn, sub_self] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hz1
  have hid := sub_one_mul_sum_id_pow z n
  rw [hzn, hgeom] at hid
  rw [ft_rho_eq, sum_rho_pow, hgeom]
  have e : (2 / (n : ℂ) * ∑ j ∈ range n, (j : ℂ) * z ^ j - 0 + 1) * (z - 1)
      = 2 / (n : ℂ) * ((z - 1) * ∑ j ∈ range n, (j : ℂ) * z ^ j) + (z - 1) := by ring
  rw [e, hid]
  field_simp
  ring

lemma ft_rho_int (r : ℤ) (hr : (r : ZMod n) ≠ 0) :
    (n : ℂ) * ft (rhoC (n := n)) (r : ZMod n) * (Real.sin (Real.pi * r / n) : ℂ)
      = Complex.I * (Real.cos (Real.pi * r / n) : ℂ) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  set y : ℝ := Real.pi * r / n with hy
  have hzexp : 𝐞 (-(r : ZMod n)) = Complex.exp (-(y : ℂ) * Complex.I) *
      Complex.exp (-(y : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    have : (-(r : ZMod n)) = (((-r : ℤ)) : ZMod n) := by push_cast; ring
    rw [this, ZMod.stdAddChar_coe]
    congr 1
    rw [hy]
    push_cast
    ring
  have h := ft_rho_mul (r : ZMod n) hr
  rw [hzexp] at h
  set E := Complex.exp (-(y : ℂ) * Complex.I) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hcos : (2 : ℂ) * Complex.cos y = Complex.exp (y * Complex.I) + E := Complex.two_cos y
  have hsin : (2 : ℂ) * Complex.sin y * Complex.I = Complex.exp (y * Complex.I) - E := by
    rw [Complex.two_sin, hE]
    linear_combination
      (Complex.exp (-(y : ℂ) * Complex.I) - Complex.exp (y * Complex.I)) * Complex.I_sq
  have hEE : E * Complex.exp (y * Complex.I) = 1 := by
    rw [hE, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h2 : E * E - 1 = E * (-(2 * Complex.sin y * Complex.I)) := by
    rw [hsin]; linear_combination hEE
  have h3 : E * E + 1 = E * (2 * Complex.cos y) := by
    rw [hcos]; linear_combination -hEE
  rw [h2, h3] at h
  have h4 : (n : ℂ) * ft (rhoC (n := n)) (r : ZMod n) * (-(2 * Complex.sin y * Complex.I))
      = 2 * Complex.cos y := by
    have := h
    have e1 : (n : ℂ) * ft (rhoC (n := n)) (r : ZMod n) * (E * (-(2 * Complex.sin y * Complex.I)))
        = E * ((n : ℂ) * ft (rhoC (n := n)) (r : ZMod n) * (-(2 * Complex.sin y * Complex.I))) := by
      ring
    rw [e1] at this
    exact mul_left_cancel₀ hE0 this
  rw [Complex.ofReal_sin, Complex.ofReal_cos]
  linear_combination (Complex.I / 2) * h4 +
    ((n : ℂ) * ft (rhoC (n := n)) (r : ZMod n) * Complex.sin y) * Complex.I_sq

end Rho

lemma intCast_ne_zero_of_abs_lt {n : ℕ} {r : ℤ} (h0 : r ≠ 0) (h : |r| < n) : (r : ZMod n) ≠ 0 := by
  intro hr
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
  exact h0 (Int.eq_zero_of_abs_lt_dvd hr h)

section Bounds

variable {n : ℕ} [NeZero n]

lemma norm_ft_rho_int_sq (r : ℤ) (hr : (r : ZMod n) ≠ 0) :
    (n : ℝ) ^ 2 * ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2 * Real.sin (Real.pi * r / n) ^ 2
      = Real.cos (Real.pi * r / n) ^ 2 := by
  have h := congrArg (fun z => ‖z‖ ^ 2) (ft_rho_int r hr)
  simp only [norm_mul, Complex.norm_natCast, Complex.norm_real, Complex.norm_I, one_mul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  linear_combination h

lemma y_facts {r : ℤ} (h0 : r ≠ 0) (h : 2 * |r| < n) :
    |Real.pi * r / n| < Real.pi / 2 ∧ 0 < Real.sin (Real.pi * r / n) ^ 2 ∧
      (Real.pi * r / n) * n = Real.pi * r := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr : (2 : ℝ) * |(r : ℝ)| < n := by exact_mod_cast h
  have hpi := Real.pi_pos
  have habs : |Real.pi * r / n| = Real.pi * |(r : ℝ)| / n := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hn]
  have h1 : |Real.pi * r / n| < Real.pi / 2 := by
    rw [habs, div_lt_iff₀ hn]
    nlinarith
  refine ⟨h1, ?_, by field_simp⟩
  have hne : Real.sin (Real.pi * r / n) ≠ 0 := by
    intro hs
    rw [Real.sin_eq_zero_iff_of_lt_of_lt] at hs
    · have : (r : ℝ) = 0 := by
        rcases mul_eq_zero.1 ((div_eq_zero_iff).1 hs |>.resolve_right hn.ne') with h' | h'
        · exact absurd h' hpi.ne'
        · exact h'
      exact h0 (by exact_mod_cast this)
    · have := (abs_lt.1 h1).1; linarith
    · have := (abs_lt.1 h1).2; linarith
  positivity

lemma ft_rho_sq_le {r : ℤ} (h0 : r ≠ 0) (h : 2 * |r| < n) :
    ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * (r : ℝ) ^ 2) := by
  have hrz : (r : ZMod n) ≠ 0 := intCast_ne_zero_of_abs_lt h0 (by omega)
  obtain ⟨hy, hs, hyn⟩ := y_facts (n := n) h0 h
  have hid := norm_ft_rho_int_sq (n := n) r hrz
  have hU := sq_mul_cos_sq_le_sin_sq hy
  set y := Real.pi * r / n
  set X := ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2
  set S := Real.sin y ^ 2
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hpi := Real.pi_pos

  have h1 : y ^ 2 * ((n : ℝ) ^ 2 * X) ≤ 1 := by
    have : y ^ 2 * ((n : ℝ) ^ 2 * X) * S ≤ 1 * S := by
      rw [← hid] at hU
      linarith [hU]
    exact le_of_mul_le_mul_right this hs
  have e : y ^ 2 * ((n : ℝ) ^ 2 * X) = Real.pi ^ 2 * (r : ℝ) ^ 2 * X := by
    have : y ^ 2 * (n : ℝ) ^ 2 = Real.pi ^ 2 * (r : ℝ) ^ 2 := by
      rw [← mul_pow, hyn, mul_pow]
    linear_combination X * this
  rw [e] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma ft_rho_le {r : ℤ} (h0 : r ≠ 0) (h : 2 * |r| < n) :
    ‖ft (rhoC (n := n)) (r : ZMod n)‖ ≤ 1 / (Real.pi * |(r : ℝ)|) := by
  have h1 := ft_rho_sq_le (n := n) h0 h
  have hb : 0 ≤ 1 / (Real.pi * |(r : ℝ)|) := by positivity
  have e : 1 / (Real.pi ^ 2 * (r : ℝ) ^ 2) = (1 / (Real.pi * |(r : ℝ)|)) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, sq_abs]
  rw [e] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb (by norm_num)).1 h1

lemma ft_rho_sq_ge {r : ℤ} (h0 : r ≠ 0) (h : 2 * |r| < n) :
    1 / (Real.pi ^ 2 * (r : ℝ) ^ 2) - 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2)
      ≤ ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2 := by
  have hrz : (r : ZMod n) ≠ 0 := intCast_ne_zero_of_abs_lt h0 (by omega)
  obtain ⟨hy, hs, hyn⟩ := y_facts (n := n) h0 h
  have hid := norm_ft_rho_int_sq (n := n) r hrz
  have hL := cot_sq_lower hy.le
  set y := Real.pi * r / n
  set X := ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2
  set S := Real.sin y ^ 2
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hpi := Real.pi_pos
  have h1 : Real.pi ^ 2 - 8 * y ^ 2 ≤ Real.pi ^ 2 * y ^ 2 * ((n : ℝ) ^ 2 * X) := by
    have : (Real.pi ^ 2 - 8 * y ^ 2) * S ≤ Real.pi ^ 2 * y ^ 2 * ((n : ℝ) ^ 2 * X) * S := by
      rw [← hid] at hL
      linarith [hL]
    exact le_of_mul_le_mul_right this hs
  have hyn2 : y ^ 2 * (n : ℝ) ^ 2 = Real.pi ^ 2 * (r : ℝ) ^ 2 := by
    rw [← mul_pow, hyn, mul_pow]

  have h2 : Real.pi ^ 2 * (n : ℝ) ^ 2 - 8 * (Real.pi ^ 2 * (r : ℝ) ^ 2)
      ≤ Real.pi ^ 2 * (Real.pi ^ 2 * (r : ℝ) ^ 2) * ((n : ℝ) ^ 2 * X) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
    have e1 : (n : ℝ) ^ 2 * (Real.pi ^ 2 - 8 * y ^ 2)
        = Real.pi ^ 2 * (n : ℝ) ^ 2 - 8 * (Real.pi ^ 2 * (r : ℝ) ^ 2) := by
      linear_combination (-8 : ℝ) * hyn2
    have e2 : (n : ℝ) ^ 2 * (Real.pi ^ 2 * y ^ 2 * ((n : ℝ) ^ 2 * X))
        = Real.pi ^ 2 * (Real.pi ^ 2 * (r : ℝ) ^ 2) * ((n : ℝ) ^ 2 * X) := by
      linear_combination (Real.pi ^ 2 * ((n : ℝ) ^ 2 * X)) * hyn2
    rw [e1, e2] at this
    exact this
  have e : 1 / (Real.pi ^ 2 * (r : ℝ) ^ 2) - 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2)
      = ((n : ℝ) ^ 2 - 8 * (r : ℝ) ^ 2) / (Real.pi ^ 2 * (r : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have hp2 : 0 < Real.pi ^ 2 := by positivity
  nlinarith [h2, hp2]

end Bounds

lemma cast_injOn {n : ℕ} (M : ℕ) (hM : 2 * M < n) :
    Set.InjOn (fun r : ℤ => (r : ZMod n)) (Icc (-(M : ℤ)) M : Finset ℤ) := by
  intro a ha b hb hab
  simp only [coe_Icc, Set.mem_Icc] at ha hb
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).1 hab
  have h2 : |b - a| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

section Reps

variable {n : ℕ} [NeZero n]

lemma image_Icc_eq_univ (M : ℕ) (hM : n = 2 * M + 1) :
    (Icc (-(M : ℤ)) M).image (fun r : ℤ => (r : ZMod n)) = univ := by
  apply Finset.eq_univ_of_card
  rw [card_image_of_injOn (cast_injOn M (by omega)), Int.card_Icc, ZMod.card]
  omega

lemma sum_Icc_rep {β : Type*} [AddCommMonoid β] (M : ℕ) (hM : n = 2 * M + 1)
    (F : ZMod n → β) : ∑ t, F t = ∑ r ∈ Icc (-(M : ℤ)) M, F (r : ZMod n) := by
  rw [← image_Icc_eq_univ M hM, sum_image (cast_injOn M (by omega))]

lemma exists_rep (M : ℕ) (hM : n = 2 * M + 1) (t : ZMod n) :
    ∃ r : ℤ, -(M : ℤ) ≤ r ∧ r ≤ M ∧ (r : ZMod n) = t := by
  have ht : t ∈ (Icc (-(M : ℤ)) M).image (fun r : ℤ => (r : ZMod n)) := by
    rw [image_Icc_eq_univ M hM]; exact mem_univ t
  obtain ⟨r, hr, e⟩ := mem_image.1 ht
  rw [mem_Icc] at hr
  exact ⟨r, hr.1, hr.2, e⟩

end Reps

lemma sum_Icc_symm {β : Type*} [AddCommMonoid β] (F : ℤ → β) (M : ℕ) :
    ∑ r ∈ Icc (-(M : ℤ)) M, F r = F 0 + ∑ s ∈ range M, (F ((s : ℤ) + 1) + F (-((s : ℤ) + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ)
        = insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Icc (-(M : ℤ)) M)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih, sum_range_succ]
    abel

lemma sum_W {β : Type*} [AddCommGroup β] (F : ℤ → β) (K : ℕ) :
    ∑ r ∈ (window K).erase 0, F r = ∑ s ∈ range K, (F ((s : ℤ) + 1) + F (-((s : ℤ) + 1))) := by
  rw [sum_erase_eq_sub (by simp [window]), window, sum_Icc_symm]
  abel

lemma mem_W {m : ℤ} {K : ℕ} : m ∈ (window K).erase 0 ↔ m ≠ 0 ∧ -(K : ℤ) ≤ m ∧ m ≤ K := by
  simp [window]

lemma sum_gIndex {β : Type*} [AddCommMonoid β] (K : ℕ) (f : ℤ → β) :
    ∑ p ∈ gIndex K, f p.2 = 3 • ∑ m ∈ (window K).erase 0, f m := by
  rw [gIndex, sum_product]
  simp only [sum_const, card_range]

lemma ft_UK {n : ℕ} [NeZero n] (lam : ZMod n) (K : ℕ) (γ : ZMod n) :
    ft (UK lam K) γ = ∑ p ∈ gIndex K, ft (rhoC (n := n)) (p.2 : ZMod n) *
      (if lam ^ p.1 * (p.2 : ZMod n) = γ then 1 else 0) :=
  ProofsC44.ft_trig (gIndex K) (fun p => ft (rhoC (n := n)) (p.2 : ZMod n))
    (fun p => lam ^ p.1 * (p.2 : ZMod n)) γ

lemma ft_UK_out {n : ℕ} [NeZero n] {lam : ZMod n} {K : ℕ} {γ : ZMod n}
    (hγ : γ ∉ GammaG lam K) : ft (UK lam K) γ = 0 := by
  rw [ft_UK]
  refine sum_eq_zero fun p hp => ?_
  rw [if_neg, mul_zero]
  intro h
  exact hγ (mem_image.2 ⟨p, hp, h⟩)

lemma norm_g0_sq {n : ℕ} (lam k : ZMod n) :
    ‖(g0 lam k : ℂ)‖ ^ 2 = if k = 0 then 0 else 1 := by
  unfold g0
  split_ifs with hk
  · simp
  · have hg : g lam k * g lam k = 1 := by
      calc g lam k * g lam k
          = (sgn k * sgn k) * (sgn (lam * k) * sgn (lam * k)) *
              (sgn (lam ^ 2 * k) * sgn (lam ^ 2 * k)) := by unfold g J; ring
        _ = 1 := by
          rw [ProofsF1.sgn_mul_self, ProofsF1.sgn_mul_self, ProofsF1.sgn_mul_self]; norm_num
    rw [Complex.norm_intCast, sq_abs]
    have : ((g lam k * g lam k : ℤ) : ℝ) = 1 := by rw [hg]; simp
    push_cast at this
    linear_combination this

lemma sum_norm_g0_sq {n : ℕ} [NeZero n] (lam : ZMod n) :
    ∑ k : ZMod n, ‖(g0 lam k : ℂ)‖ ^ 2 = (n : ℝ) - 1 := by
  simp_rw [norm_g0_sq]
  have h : ∀ k : ZMod n, (if k = 0 then (0 : ℝ) else 1) = 1 - if k = 0 then 1 else 0 := by
    intro k; split_ifs <;> ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, sum_ite_eq']
  simp

lemma g0_mass {n : ℕ} [NeZero n] (lam : ZMod n) :
    ∑ β, ‖ft (fun k => (g0 lam k : ℂ)) β‖ ^ 2 = ((n : ℝ) - 1) / n := by
  rw [ProofsC44.parseval, sum_norm_g0_sq]
  ring

lemma norm_rhoC_natCast_sq {n : ℕ} [NeZero n] (j : ℕ) (hj : j < n) :
    ‖rhoC (j : ZMod n)‖ ^ 2 = ((2 * (j : ℝ) - n) / n) ^ 2 - if j = 0 then 1 else 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [rhoC_natCast j hj]
  split_ifs with h
  · subst h
    have e1 : (2 * ((0 : ℕ) : ℂ) - n) / n + 1 = 0 := by field_simp; push_cast; ring
    have e2 : ((2 * ((0 : ℕ) : ℝ) - n) / n) ^ 2 - 1 = 0 := by field_simp; push_cast; ring
    rw [e1, e2, norm_zero]; norm_num
  · have : (2 * (j : ℂ) - n) / n + 0 = (((2 * (j : ℝ) - n) / n : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_zero]

lemma rho_mass {n : ℕ} [NeZero n] :
    ∑ t : ZMod n, ‖ft (rhoC (n := n)) t‖ ^ 2
      = ((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * (n : ℝ) ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [ProofsC44.parseval]
  have h1 : ∑ k : ZMod n, ‖rhoC k‖ ^ 2 = ∑ j ∈ range n, ‖rhoC (j : ZMod n)‖ ^ 2 := by
    rw [← sum_val' (fun j => ‖rhoC (j : ZMod n)‖ ^ 2)]
    simp only [ZMod.natCast_zmod_val]
  rw [h1, sum_congr rfl (fun j hj => norm_rhoC_natCast_sq j (mem_range.1 hj)), sum_sub_distrib,
    sum_ite_eq']
  have h0 : 0 ∈ range n := mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [if_pos h0]
  have h2 : ∑ j ∈ range n, ((2 * (j : ℝ) - n) / n) ^ 2
      = (∑ j ∈ range n, (2 * (j : ℝ) - n) ^ 2) / (n : ℝ) ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [div_pow]
  rw [h2, sum_sq_lin]
  field_simp
  ring

lemma zmod2_no_root : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide

section Struct

variable {n : ℕ} [NeZero n] [Fact n.Prime] {lam : ZMod n}

lemma n_ne_two (hlam : lam ^ 2 + lam + 1 = 0) : n ≠ 2 := by
  rintro rfl
  exact zmod2_no_root lam hlam

lemma n_odd (hlam : lam ^ 2 + lam + 1 = 0) : n = 2 * (n / 2) + 1 := by
  obtain ⟨k, hk⟩ := ProofsF1.odd_of_prime (n := n) (n_ne_two hlam)
  omega

lemma g0_eq_rho (hlam : lam ^ 2 + lam + 1 = 0) (k : ZMod n) :
    (g0 lam k : ℂ) = rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k) := by
  by_cases hk : k = 0
  · subst hk; simp [g0, rhoC]
  have hn2 := n_ne_two hlam
  have hl := ProofsF1.lam_ne_zero hlam
  have h1 : lam * k ≠ 0 := mul_ne_zero hl hk
  have h2 : lam ^ 2 * k ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl) hk
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hsign := ProofsF1.carrySign n hn2 lam hlam k hk
  have e : rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k)
      = (2 * ((k.val : ℂ) + ((lam * k).val : ℂ) + ((lam ^ 2 * k).val : ℂ)) - 3 * n) / n := by
    unfold rhoC
    rw [if_neg hk, if_neg h1, if_neg h2]
    field_simp
    ring
  rw [e]
  unfold g0
  rw [if_neg hk, hsign]
  rcases ProofsF1.carrySum n hn2 lam hlam k hk with h | h
  · rw [if_pos h]
    have hc : (k.val : ℂ) + ((lam * k).val : ℂ) + ((lam ^ 2 * k).val : ℂ) = n := by
      exact_mod_cast h
    rw [hc]; field_simp; push_cast; ring
  · have hne : k.val + (lam * k).val + (lam ^ 2 * k).val ≠ n := by
      rw [h]; have := (Fact.out : n.Prime).pos; omega
    rw [if_neg hne]
    have hc : (k.val : ℂ) + ((lam * k).val : ℂ) + ((lam ^ 2 * k).val : ℂ) = 2 * n := by
      exact_mod_cast h
    rw [hc]; field_simp; push_cast; ring

omit [Fact n.Prime] in
lemma ft_add3 (f1 f2 f3 : ZMod n → ℂ) (γ : ZMod n) :
    ft (fun k => f1 k + f2 k + f3 k) γ = ft f1 γ + ft f2 γ + ft f3 γ := by
  simp only [ProofsC44.ft_eq, add_mul, Finset.sum_add_distrib, mul_add]

lemma ft_dilate (f : ZMod n → ℂ) (c : ZMod n) (hc : c ≠ 0) (γ : ZMod n) :
    ft (fun k => f (c * k)) γ = ft f (c⁻¹ * γ) := by
  rw [ProofsC44.ft_eq, ProofsC44.ft_eq]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun u => f u * 𝐞 (-(c⁻¹ * γ * u)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : c⁻¹ * γ * (c * k) = γ * k := by
    calc c⁻¹ * γ * (c * k) = (c⁻¹ * c) * (γ * k) := by ring
      _ = γ * k := by rw [inv_mul_cancel₀ hc, one_mul]
  show f (c * k) * 𝐞 (-(γ * k)) = f (c * k) * 𝐞 (-(c⁻¹ * γ * (c * k)))
  rw [e]

end Struct

noncomputable def Gh {n : ℕ} [NeZero n] (lam β : ZMod n) : ℂ :=
  ft (rhoC (n := n)) β + ft (rhoC (n := n)) (lam * β) + ft (rhoC (n := n)) (lam ^ 2 * β)

section Struct2

variable {n : ℕ} [NeZero n] [Fact n.Prime] {lam : ZMod n}

lemma ft_g0 (hlam : lam ^ 2 + lam + 1 = 0) (β : ZMod n) :
    ft (fun k => (g0 lam k : ℂ)) β = Gh lam β := by
  have hl := ProofsF1.lam_ne_zero hlam
  have h3 := ProofsF1.lam_cube hlam
  have hinv1 : lam⁻¹ = lam ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h3)
  have hinv2 : (lam ^ 2)⁻¹ = lam := inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact h3)
  have hf : (fun k => (g0 lam k : ℂ)) = fun k => rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k) :=
    funext (g0_eq_rho hlam)
  rw [hf]
  have h := ft_add3 (rhoC (n := n)) (fun k => rhoC (lam * k)) (fun k => rhoC (lam ^ 2 * k)) β
  rw [h, ft_dilate rhoC lam hl β, ft_dilate rhoC (lam ^ 2) (pow_ne_zero 2 hl) β, hinv1, hinv2]
  unfold Gh
  ring

lemma Gh_lam (hlam : lam ^ 2 + lam + 1 = 0) (β : ZMod n) : Gh lam (lam * β) = Gh lam β := by
  have h3 := ProofsF1.lam_cube hlam
  have e1 : lam * (lam * β) = lam ^ 2 * β := by ring
  have e2 : lam ^ 2 * (lam * β) = β := by
    calc lam ^ 2 * (lam * β) = lam ^ 3 * β := by ring
      _ = β := by rw [h3, one_mul]
  unfold Gh
  rw [e1, e2]
  ring

lemma Gh_pow (hlam : lam ^ 2 + lam + 1 = 0) (j : ℕ) (β : ZMod n) :
    Gh lam (lam ^ j * β) = Gh lam β := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : lam ^ (j + 1) * β = lam * (lam ^ j * β) := by ring
    rw [e, Gh_lam hlam, ih]

lemma small_sq_bound {K : ℕ} {a b : ℤ} (ha : |a| ≤ K) (hb : |b| ≤ K) :
    a ^ 2 + a * b + b ^ 2 ≤ 3 * (K : ℤ) ^ 2 := by
  rw [abs_le] at ha hb
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have p1 := mul_nonneg (sub_nonneg.2 ha2) (neg_le_iff_add_nonneg.1 ha1)
  have p2 := mul_nonneg (sub_nonneg.2 hb2) (neg_le_iff_add_nonneg.1 hb1)
  have p3 := mul_nonneg (sub_nonneg.2 ha2) (neg_le_iff_add_nonneg.1 hb1)
  have p4 := mul_nonneg (sub_nonneg.2 hb2) (neg_le_iff_add_nonneg.1 ha1)
  nlinarith

omit [NeZero n] in
lemma contra1 (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) {a b : ℤ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hb0 : b ≠ 0) (h : (a : ZMod n) = lam * b) : False := by
  have hN := ProofsC44d.normLemma n lam hlam a (-b) (by simp [hb0])
    (by push_cast; rw [h]; ring)
  have hs := small_sq_bound ha hb
  have hK' : 3 * (K : ℤ) ^ 2 < n := by exact_mod_cast hK
  have e : a ^ 2 - a * -b + (-b) ^ 2 = a ^ 2 + a * b + b ^ 2 := by ring
  rw [e] at hN
  linarith

omit [NeZero n] in
lemma contra2 (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) {a b : ℤ}
    (ha : |a| ≤ K) (hb : |b| ≤ K) (hb0 : b ≠ 0) (h : (a : ZMod n) = lam ^ 2 * b) : False := by
  have hN := ProofsC44d.normLemma n lam hlam (a + b) b (by simp [hb0])
    (by push_cast; rw [h]; linear_combination (b : ZMod n) * hlam)
  have hs := small_sq_bound ha hb
  have hK' : 3 * (K : ℤ) ^ 2 < n := by exact_mod_cast hK
  have e : (a + b) ^ 2 - (a + b) * b + b ^ 2 = a ^ 2 + a * b + b ^ 2 := by ring
  rw [e] at hN
  linarith

omit [NeZero n] in
lemma cast_eq_small {K : ℕ} (hK : 2 * K < n) {a b : ℤ} (ha : |a| ≤ K) (hb : |b| ≤ K)
    (h : (a : ZMod n) = b) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).1 h
  rw [abs_le] at ha hb
  have h2 : |b - a| < (n : ℤ) := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  omega

omit [NeZero n] in

lemma phi_injOn (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    Set.InjOn (fun p : ℕ × ℤ => lam ^ p.1 * (p.2 : ZMod n)) (gIndex K : Set (ℕ × ℤ)) := by
  rintro ⟨j, m⟩ hp ⟨j', m'⟩ hq hpq
  simp only [gIndex, mem_coe, mem_product, mem_range, mem_W] at hp hq
  simp only at hpq
  obtain ⟨hj, hm0, hm1, hm2⟩ := hp
  obtain ⟨hj', hm0', hm1', hm2'⟩ := hq
  have hl := ProofsF1.lam_ne_zero hlam
  have h2K : 2 * K < n := by nlinarith
  have ha : |m| ≤ K := abs_le.2 ⟨hm1, hm2⟩
  have hb : |m'| ≤ K := abs_le.2 ⟨hm1', hm2'⟩
  interval_cases j <;> interval_cases j' <;> (try simp only [pow_zero, one_mul, pow_one] at hpq)
  · rw [cast_eq_small h2K ha hb hpq]
  · exact (contra1 hlam hK ha hb hm0' hpq).elim
  · exact (contra2 hlam hK ha hb hm0' hpq).elim
  · exact (contra1 hlam hK hb ha hm0 hpq.symm).elim
  · rw [cast_eq_small h2K ha hb (mul_left_cancel₀ hl hpq)]
  · have : (m : ZMod n) = lam * m' := mul_left_cancel₀ hl (by rw [hpq]; ring)
    exact (contra1 hlam hK ha hb hm0' this).elim
  · exact (contra2 hlam hK hb ha hm0 hpq.symm).elim
  · have : (m' : ZMod n) = lam * m := mul_left_cancel₀ hl (by rw [← hpq]; ring)
    exact (contra1 hlam hK hb ha hm0 this).elim
  · rw [cast_eq_small h2K ha hb (mul_left_cancel₀ (pow_ne_zero 2 hl) hpq)]

omit [NeZero n] in
lemma sum_GammaG {β : Type*} [AddCommMonoid β] (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ}
    (hK : 3 * K ^ 2 < n) (F : ZMod n → β) :
    ∑ γ ∈ GammaG lam K, F γ = ∑ p ∈ gIndex K, F (lam ^ p.1 * (p.2 : ZMod n)) := by
  unfold GammaG
  exact sum_image (phi_injOn hlam hK)

lemma ft_UK_at (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) {q : ℕ × ℤ}
    (hq : q ∈ gIndex K) :
    ft (UK lam K) (lam ^ q.1 * (q.2 : ZMod n)) = ft (rhoC (n := n)) (q.2 : ZMod n) := by
  rw [ft_UK, Finset.sum_eq_single q]
  · simp
  · intro p hp hpq
    rw [if_neg, mul_zero]
    intro h
    exact hpq (phi_injOn hlam hK hp hq h)
  · intro h; exact absurd hq h

lemma DG_eq (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    DG lam K = ∑ p ∈ gIndex K,
        ‖ft (rhoC (n := n)) (lam * (p.2 : ZMod n)) +
          ft (rhoC (n := n)) (lam ^ 2 * (p.2 : ZMod n))‖ ^ 2
      + ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 := by
  have hpar : DG lam K = ∑ β, ‖ft (fun k => (g0 lam k : ℂ)) β - ft (UK lam K) β‖ ^ 2 := by
    unfold DG
    rw [← ProofsC44.parseval]
    refine sum_congr rfl fun β _ => ?_
    rw [show ft (fun x => (g0 lam x : ℂ) - UK lam K x) β
        = ft (fun k => (g0 lam k : ℂ)) β - ft (UK lam K) β from ProofsC44.ft_sub _ _ β]
  rw [hpar, ← sum_add_sum_compl (GammaG lam K), compl_eq_univ_sdiff, sum_GammaG hlam hK]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [ft_UK_at hlam hK hp, ft_g0 hlam, Gh_pow hlam]
    unfold Gh
    congr 2
    ring
  · refine sum_congr rfl fun γ hγ => ?_
    rw [ft_UK_out (by simpa using hγ), sub_zero]

lemma mass_eq (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    ((n : ℝ) - 1) / n = ∑ p ∈ gIndex K, ‖Gh lam (p.2 : ZMod n)‖ ^ 2
      + ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 := by
  rw [← g0_mass lam, ← sum_add_sum_compl (GammaG lam K), compl_eq_univ_sdiff,
    sum_GammaG hlam hK]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [ft_g0 hlam, Gh_pow hlam]

end Struct2

lemma harmonic_cast (K : ℕ) : (harmonic K : ℝ) = ∑ s ∈ range K, 1 / ((s : ℝ) + 1) := by
  unfold harmonic
  push_cast
  simp [one_div]

lemma sum_W_inv_abs (K : ℕ) : ∑ m ∈ (window K).erase 0, 1 / |(m : ℝ)| = 2 * (harmonic K : ℝ) := by
  rw [sum_W (fun m : ℤ => 1 / |(m : ℝ)|) K, harmonic_cast, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  push_cast
  rw [abs_neg, abs_of_pos hs]
  ring

lemma card_W (K : ℕ) : ((window K).erase 0).card = 2 * K := by
  rw [card_erase_of_mem (by simp [window]), window, Int.card_Icc]
  omega

lemma sum_gIndex_real (K : ℕ) (f : ℤ → ℝ) :
    ∑ p ∈ gIndex K, f p.2 = 3 * ∑ m ∈ (window K).erase 0, f m := by
  rw [sum_gIndex, nsmul_eq_mul]
  norm_num

lemma RG_pos {n K : ℕ} (hK : 3 * K ^ 2 < n) : 0 < RG n K := by
  unfold RG
  have hK' : (3 : ℝ) * (K : ℝ) ^ 2 < n := by exact_mod_cast hK
  have hlt : (K : ℝ) < Real.sqrt (4 * (n : ℝ) - 3 * (K : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg K)]
    nlinarith
  linarith

lemma norm_add_sq_ge (a c : ℂ) : (‖a‖ - ‖c‖) ^ 2 ≤ ‖a + c‖ ^ 2 := by
  have h := abs_norm_sub_norm_le a (-c)
  rw [norm_neg, sub_neg_eq_add] at h
  have := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs] at this

lemma norm_add_sq_le (a c : ℂ) : ‖a + c‖ ^ 2 ≤ (‖a‖ + ‖c‖) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a c) 2

noncomputable def Tsum (n : ℕ) [NeZero n] (M K : ℕ) : ℝ :=
  ∑ i ∈ range (M - K), (‖ft (rhoC (n := n)) ((((K + i : ℕ) : ℤ) + 1 : ℤ) : ZMod n)‖ ^ 2 +
    ‖ft (rhoC (n := n)) ((-(((K + i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)‖ ^ 2)

section Tail

variable {n : ℕ} [NeZero n]

lemma rho_split (M K : ℕ) (hodd : n = 2 * M + 1) (hKM : K ≤ M) :
    ((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * (n : ℝ) ^ 2)
      = ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ ^ 2 + Tsum n M K := by
  rw [← rho_mass, sum_Icc_rep M hodd,
    sum_Icc_symm (fun r : ℤ => ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2) M,
    sum_W (fun r : ℤ => ‖ft (rhoC (n := n)) (r : ZMod n)‖ ^ 2) K, Tsum,
    ← sum_range_add_sum_Ico _ hKM, sum_Ico_eq_sum_range]
  simp only [Int.cast_zero, ft_rho_zero, norm_zero]
  ring

lemma T_upper (M K : ℕ) (hodd : n = 2 * M + 1) :
    Tsum n M K ≤ 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1 / 2)) := by
  have hpi := Real.pi_pos
  have hterm : ∀ i ∈ range (M - K),
      (‖ft (rhoC (n := n)) ((((K + i : ℕ) : ℤ) + 1 : ℤ) : ZMod n)‖ ^ 2 +
        ‖ft (rhoC (n := n)) ((-(((K + i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)‖ ^ 2)
      ≤ 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + i + 1) ^ 2) := by
    intro i hi
    rw [mem_range] at hi
    have hr0 : (((K + i : ℕ) : ℤ) + 1) ≠ 0 := by omega
    have hr0' : (-(((K + i : ℕ) : ℤ) + 1)) ≠ 0 := by omega
    have hrlt : 2 * |(((K + i : ℕ) : ℤ) + 1)| < (n : ℤ) := by
      rw [abs_of_pos (by omega)]; omega
    have hrlt' : 2 * |(-(((K + i : ℕ) : ℤ) + 1))| < (n : ℤ) := by
      rw [abs_neg, abs_of_pos (by omega)]; omega
    have h1 := ft_rho_sq_le (n := n) hr0 hrlt
    have h2 := ft_rho_sq_le (n := n) hr0' hrlt'
    have e1 : ((((K + i : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 = ((K : ℝ) + i + 1) ^ 2 := by push_cast; ring
    have e2 : (((-(((K + i : ℕ) : ℤ) + 1)) : ℤ) : ℝ) ^ 2 = ((K : ℝ) + i + 1) ^ 2 := by
      push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    have e3 : 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + i + 1) ^ 2)
        = 1 / (Real.pi ^ 2 * ((K : ℝ) + i + 1) ^ 2) +
          1 / (Real.pi ^ 2 * ((K : ℝ) + i + 1) ^ 2) := by
      field_simp; ring
    rw [e3]
    linarith
  unfold Tsum
  calc _ ≤ ∑ i ∈ range (M - K), 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + i + 1) ^ 2) := sum_le_sum hterm
    _ = 2 / Real.pi ^ 2 * ∑ i ∈ range (M - K), 1 / ((K : ℝ) + i + 1) ^ 2 := by rw [mul_sum]
    _ ≤ 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := sum_inv_sq_le K (M - K)
      have : 0 ≤ 1 / ((K : ℝ) + ((M - K : ℕ) : ℝ) + 1 / 2) := by positivity
      linarith

lemma T_lower (M K : ℕ) (hodd : n = 2 * M + 1) (hKM : K ≤ M) :
    2 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1) - 2 / ((n : ℝ) + 1)) - 8 / (Real.pi ^ 2 * (n : ℝ))
      ≤ Tsum n M K := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hterm : ∀ i ∈ range (M - K),
      2 / Real.pi ^ 2 * (1 / ((K : ℝ) + i + 1) ^ 2) - 16 / (Real.pi ^ 2 * (n : ℝ) ^ 2)
      ≤ (‖ft (rhoC (n := n)) ((((K + i : ℕ) : ℤ) + 1 : ℤ) : ZMod n)‖ ^ 2 +
        ‖ft (rhoC (n := n)) ((-(((K + i : ℕ) : ℤ) + 1) : ℤ) : ZMod n)‖ ^ 2) := by
    intro i hi
    rw [mem_range] at hi
    have hr0 : (((K + i : ℕ) : ℤ) + 1) ≠ 0 := by omega
    have hr0' : (-(((K + i : ℕ) : ℤ) + 1)) ≠ 0 := by omega
    have hrlt : 2 * |(((K + i : ℕ) : ℤ) + 1)| < (n : ℤ) := by
      rw [abs_of_pos (by omega)]; omega
    have hrlt' : 2 * |(-(((K + i : ℕ) : ℤ) + 1))| < (n : ℤ) := by
      rw [abs_neg, abs_of_pos (by omega)]; omega
    have h1 := ft_rho_sq_ge (n := n) hr0 hrlt
    have h2 := ft_rho_sq_ge (n := n) hr0' hrlt'
    have e1 : ((((K + i : ℕ) : ℤ) + 1 : ℤ) : ℝ) ^ 2 = ((K : ℝ) + i + 1) ^ 2 := by push_cast; ring
    have e2 : (((-(((K + i : ℕ) : ℤ) + 1)) : ℤ) : ℝ) ^ 2 = ((K : ℝ) + i + 1) ^ 2 := by
      push_cast; ring
    rw [e1] at h1
    rw [e2] at h2
    have e3 : 2 / Real.pi ^ 2 * (1 / ((K : ℝ) + i + 1) ^ 2) - 16 / (Real.pi ^ 2 * (n : ℝ) ^ 2)
        = (1 / (Real.pi ^ 2 * ((K : ℝ) + i + 1) ^ 2) - 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2)) +
          (1 / (Real.pi ^ 2 * ((K : ℝ) + i + 1) ^ 2) - 8 / (Real.pi ^ 2 * (n : ℝ) ^ 2)) := by
      field_simp; ring
    rw [e3]
    linarith
  unfold Tsum
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hsum
  have hlow := sum_inv_sq_ge K (M - K)
  have hMK : ((M - K : ℕ) : ℝ) = (M : ℝ) - K := by rw [Nat.cast_sub hKM]
  have hM1 : 1 / ((K : ℝ) + ((M - K : ℕ) : ℝ) + 1) = 2 / ((n : ℝ) + 1) := by
    rw [hMK]
    have : (n : ℝ) = 2 * M + 1 := by exact_mod_cast hodd
    rw [this]
    field_simp
    ring
  rw [hM1] at hlow
  have hcnt : ((M - K : ℕ) : ℝ) * (16 / (Real.pi ^ 2 * (n : ℝ) ^ 2))
      ≤ 8 / (Real.pi ^ 2 * (n : ℝ)) := by
    rw [hMK]
    have hn' : (n : ℝ) = 2 * M + 1 := by exact_mod_cast hodd
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 < Real.pi ^ 2 * (n : ℝ) := by positivity
    have h16 : 16 * ((M : ℝ) - K) ≤ 8 * n := by rw [hn']; linarith
    nlinarith [mul_le_mul_of_nonneg_right h16 hp.le]
  have hpos : 0 ≤ 2 / Real.pi ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hlow hpos
  linarith

end Tail

section Final

variable {n : ℕ} [NeZero n] [Fact n.Prime] {lam : ZMod n}

lemma rep_bound (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) {m : ℤ}
    (hm0 : m ≠ 0) (hmK : |m| ≤ K) {c : ZMod n} (hc : c = lam ∨ c = lam ^ 2) :
    ‖ft (rhoC (n := n)) (c * (m : ZMod n))‖ ≤ 1 / (Real.pi * RG n K) := by
  set M := n / 2 with hMdef
  have hodd : n = 2 * M + 1 := n_odd hlam
  obtain ⟨r, hr1, hr2, hr⟩ := exists_rep M hodd (c * (m : ZMod n))
  have hl := ProofsF1.lam_ne_zero hlam
  have hc0 : c ≠ 0 := by
    rcases hc with rfl | rfl
    · exact hl
    · exact pow_ne_zero 2 hl
  have h2K : 2 * K < n := by nlinarith
  have hm_ne : (m : ZMod n) ≠ 0 := by
    apply intCast_ne_zero_of_abs_lt hm0
    have : (2 * K : ℤ) < n := by exact_mod_cast h2K
    linarith
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero] at hr
    rcases mul_eq_zero.1 hr.symm with h | h
    · exact hc0 h
    · exact hm_ne h
  have hn' : (n : ℤ) = 2 * M + 1 := by exact_mod_cast hodd
  have habs : |r| ≤ (M : ℤ) := abs_le.2 ⟨hr1, hr2⟩
  have hr_lt : 2 * |r| < (n : ℤ) := by linarith
  have hb := ft_rho_le (n := n) hr0 hr_lt
  rw [← hr]
  have hkey : (n : ℤ) ≤ r ^ 2 + r * m + m ^ 2 := by
    rcases hc with hc | hc
    · rw [hc] at hr
      have := ProofsC44d.normLemma n lam hlam r (-m) (by simp [hm0])
        (by push_cast; rw [hr]; ring)
      have e : r ^ 2 - r * -m + (-m) ^ 2 = r ^ 2 + r * m + m ^ 2 := by ring
      linarith
    · rw [hc] at hr
      have := ProofsC44d.normLemma n lam hlam (r + m) m (by simp [hm0])
        (by push_cast; rw [hr]; linear_combination (m : ZMod n) * hlam)
      have e : (r + m) ^ 2 - (r + m) * m + m ^ 2 = r ^ 2 + r * m + m ^ 2 := by ring
      linarith
  have hkey2 : (n : ℤ) ≤ |r| ^ 2 + K * |r| + (K : ℤ) ^ 2 := by
    have h1 : r * m ≤ |r| * K := by
      calc r * m ≤ |r * m| := le_abs_self _
        _ = |r| * |m| := abs_mul r m
        _ ≤ |r| * K := mul_le_mul_of_nonneg_left hmK (abs_nonneg r)
    have h2 : m ^ 2 ≤ (K : ℤ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg m) hmK 2
    have h3 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    linarith
  have hkeyR : (n : ℝ) ≤ |(r : ℝ)| ^ 2 + (K : ℝ) * |(r : ℝ)| + (K : ℝ) ^ 2 := by
    have := (Int.cast_le (R := ℝ)).2 hkey2
    push_cast at this
    exact this
  have hR := R_le (abs_nonneg (r : ℝ)) (Nat.cast_nonneg K) hkeyR
  have hRpos := RG_pos (n := n) hK
  have hpi := Real.pi_pos
  calc ‖ft (rhoC (n := n)) (r : ZMod n)‖ ≤ 1 / (Real.pi * |(r : ℝ)|) := hb
    _ ≤ 1 / (Real.pi * RG n K) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul_of_nonneg_left hR hpi.le

lemma C_bound (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) {m : ℤ}
    (hm : m ∈ (window K).erase 0) :
    ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖
      ≤ 2 / (Real.pi * RG n K) := by
  rw [mem_W] at hm
  obtain ⟨hm0, hm1, hm2⟩ := hm
  have hmK : |m| ≤ K := abs_le.2 ⟨hm1, hm2⟩
  have h2 := rep_bound hlam hK hm0 hmK (Or.inl rfl)
  have h3 := rep_bound hlam hK hm0 hmK (Or.inr rfl)
  calc _ ≤ ‖ft (rhoC (n := n)) (lam * (m : ZMod n))‖ +
        ‖ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ := norm_add_le _ _
    _ ≤ 1 / (Real.pi * RG n K) + 1 / (Real.pi * RG n K) := add_le_add h2 h3
    _ = 2 / (Real.pi * RG n K) := by ring

lemma SX_bound (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ *
        ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖
      ≤ 4 / (Real.pi ^ 2 * RG n K) * (harmonic K : ℝ) := by
  have hR := RG_pos (n := n) hK
  have hpi := Real.pi_pos
  have h2K : 2 * K < n := by nlinarith
  have hterm : ∀ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ *
        ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖
      ≤ 2 / (Real.pi ^ 2 * RG n K) * (1 / |(m : ℝ)|) := by
    intro m hm
    have hC := C_bound hlam hK hm
    rw [mem_W] at hm
    obtain ⟨hm0, hm1, hm2⟩ := hm
    have hmK : |m| ≤ K := abs_le.2 ⟨hm1, hm2⟩
    have hm_lt : 2 * |m| < (n : ℤ) := by
      have : (2 * K : ℤ) < n := by exact_mod_cast h2K
      linarith
    have h1 := ft_rho_le (n := n) hm0 hm_lt
    have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hmpos : 0 < |(m : ℝ)| := abs_pos.2 hmr
    calc _ ≤ (1 / (Real.pi * |(m : ℝ)|)) * (2 / (Real.pi * RG n K)) :=
          mul_le_mul h1 hC (norm_nonneg _) (by positivity)
      _ = 2 / (Real.pi ^ 2 * RG n K) * (1 / |(m : ℝ)|) := by field_simp
  calc _ ≤ ∑ m ∈ (window K).erase 0, 2 / (Real.pi ^ 2 * RG n K) * (1 / |(m : ℝ)|) :=
        sum_le_sum hterm
    _ = 2 / (Real.pi ^ 2 * RG n K) * ∑ m ∈ (window K).erase 0, 1 / |(m : ℝ)| := by rw [mul_sum]
    _ = 4 / (Real.pi ^ 2 * RG n K) * (harmonic K : ℝ) := by
      rw [sum_W_inv_abs]; ring

lemma SY_bound (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    ∑ m ∈ (window K).erase 0,
        ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2
      ≤ 8 * (K : ℝ) / (Real.pi ^ 2 * RG n K ^ 2) := by
  have hR := RG_pos (n := n) hK
  have hpi := Real.pi_pos
  have hterm : ∀ m ∈ (window K).erase 0,
      ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2
        ≤ (2 / (Real.pi * RG n K)) ^ 2 :=
    fun m hm => pow_le_pow_left₀ (norm_nonneg _) (C_bound hlam hK hm) 2
  calc _ ≤ ∑ m ∈ (window K).erase 0, (2 / (Real.pi * RG n K)) ^ 2 := sum_le_sum hterm
    _ = (((window K).erase 0).card : ℝ) * (2 / (Real.pi * RG n K)) ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
    _ = 8 * (K : ℝ) / (Real.pi ^ 2 * RG n K ^ 2) := by
      rw [card_W]; push_cast; field_simp; ring

lemma core_bounds (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) (M : ℕ)
    (hodd : n = 2 * M + 1) (hKM : K ≤ M) :
    DG lam K ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 + 3 * Tsum n M K +
        6 * ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ *
          ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ∧
      2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 + 3 * Tsum n M K -
        6 * ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ *
          ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ -
        3 * ∑ m ∈ (window K).erase 0,
          ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) +
            ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2
        ≤ ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hD := DG_eq hlam hK
  have hm := mass_eq hlam hK
  have hrho := rho_split (n := n) M K hodd hKM
  rw [sum_gIndex_real K (fun m : ℤ =>
    ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2)]
    at hD
  have hG : ∑ p ∈ gIndex K, ‖Gh lam (p.2 : ZMod n)‖ ^ 2
      = 3 * ∑ m ∈ (window K).erase 0, ‖Gh lam (m : ZMod n)‖ ^ 2 :=
    sum_gIndex_real K (fun m : ℤ => ‖Gh lam (m : ZMod n)‖ ^ 2)
  have hsplit : ∀ m : ℤ, Gh lam (m : ZMod n) = ft (rhoC (n := n)) (m : ZMod n) +
      (ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))) := by
    intro m; unfold Gh; ring
  have hlo : ∑ m ∈ (window K).erase 0,
        (‖ft (rhoC (n := n)) (m : ZMod n)‖ ^ 2 - 2 * (‖ft (rhoC (n := n)) (m : ZMod n)‖ *
          ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖) +
        ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2)
      ≤ ∑ m ∈ (window K).erase 0, ‖Gh lam (m : ZMod n)‖ ^ 2 := by
    refine sum_le_sum fun m _ => ?_
    rw [hsplit m]
    have := norm_add_sq_ge (ft (rhoC (n := n)) (m : ZMod n))
      (ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n)))
    nlinarith [this]
  have hhi : ∑ m ∈ (window K).erase 0, ‖Gh lam (m : ZMod n)‖ ^ 2 ≤ ∑ m ∈ (window K).erase 0,
        (‖ft (rhoC (n := n)) (m : ZMod n)‖ ^ 2 + 2 * (‖ft (rhoC (n := n)) (m : ZMod n)‖ *
          ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖) +
        ‖ft (rhoC (n := n)) (lam * (m : ZMod n)) +
          ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n))‖ ^ 2) := by
    refine sum_le_sum fun m _ => ?_
    rw [hsplit m]
    have := norm_add_sq_le (ft (rhoC (n := n)) (m : ZMod n))
      (ft (rhoC (n := n)) (lam * (m : ZMod n)) + ft (rhoC (n := n)) (lam ^ 2 * (m : ZMod n)))
    nlinarith [this]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hlo
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hhi
  have hkey : ((n : ℝ) - 1) / n - 3 * (((n : ℝ) - 1) * ((n : ℝ) - 2) / (3 * (n : ℝ) ^ 2))
      = 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    field_simp; ring
  constructor
  · linarith
  · linarith

end Final

theorem gApproxSharp : KeyaiFormal.GApproxSharp := by
  intro n _ _ lam hlam K hK1 hK
  set M := n / 2 with hMdef
  have hodd : n = 2 * M + 1 := n_odd hlam
  have hKM : K ≤ M := by nlinarith
  obtain ⟨hD, -⟩ := core_bounds hlam hK M hodd hKM
  have hT := T_upper (n := n) M K hodd
  have hX := SX_bound hlam hK
  have hR := RG_pos (n := n) hK
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h2n : 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 < 2 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hn]
    nlinarith
  have e1 : 3 * (2 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1 / 2)))
      = 6 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) := by
    field_simp; ring
  have e2 : 6 * (4 / (Real.pi ^ 2 * RG n K) * (harmonic K : ℝ))
      = 24 / Real.pi ^ 2 * (harmonic K : ℝ) / RG n K := by
    field_simp; ring
  linarith

theorem gTailLower : KeyaiFormal.GTailLower := by
  intro n _ _ lam hlam K hK1 hK
  set M := n / 2 with hMdef
  have hodd : n = 2 * M + 1 := n_odd hlam
  have hKM : K ≤ M := by nlinarith
  obtain ⟨-, hL⟩ := core_bounds hlam hK M hodd hKM
  have hT := T_lower (n := n) M K hodd hKM
  have hX := SX_bound hlam hK
  have hY := SY_bound hlam hK
  have hR := RG_pos (n := n) hK
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : 0 ≤ 2 * ((n : ℝ) - 1) / (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    apply div_nonneg _ (by positivity)
    linarith
  have e1 : 3 * (2 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1) - 2 / ((n : ℝ) + 1)) -
      8 / (Real.pi ^ 2 * (n : ℝ)))
      = 6 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1) - 2 / ((n : ℝ) + 1)) -
        24 / (Real.pi ^ 2 * (n : ℝ)) := by
    ring
  have e2 : 24 / Real.pi ^ 2 * ((harmonic K : ℝ) / RG n K + (K : ℝ) / RG n K ^ 2)
      = 6 * (4 / (Real.pi ^ 2 * RG n K) * (harmonic K : ℝ)) +
        3 * (8 * (K : ℝ) / (Real.pi ^ 2 * RG n K ^ 2)) := by
    field_simp; ring
  linarith

theorem dG_le_of_sharp {n : ℕ} [NeZero n] [Fact n.Prime] {lam : ZMod n}
    (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK1 : 1 ≤ K) (hK : 3 * K ^ 2 < n) {η : ℝ}
    (h : 6 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) + 2 / (n : ℝ) +
        24 / Real.pi ^ 2 * (harmonic K : ℝ) / RG n K ≤ η) :
    DG lam K ≤ η :=
  (gApproxSharp n lam hlam K hK1 hK).le.trans h

theorem tail0_le_DG {n : ℕ} [NeZero n] [Fact n.Prime] {lam : ZMod n}
    (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} (hK : 3 * K ^ 2 < n) :
    ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 ≤ DG lam K := by
  rw [DG_eq hlam hK]
  have : 0 ≤ ∑ p ∈ gIndex K,
      ‖ft (rhoC (n := n)) (lam * (p.2 : ZMod n)) +
        ft (rhoC (n := n)) (lam ^ 2 * (p.2 : ZMod n))‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

end KeyaiFormal.ProofsC44G2
