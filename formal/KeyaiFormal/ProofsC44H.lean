import Mathlib
import KeyaiFormal.StatementsC44H
import KeyaiFormal.ProofsC44

/-! A correlation bound for approximation by a finite trigonometric sum. -/

namespace KeyaiFormal.ProofsC44H

open KeyaiFormal Finset KeyaiFormal.ProofsC44

local notation "𝐞" => ZMod.stdAddChar

theorem heavyCore : KeyaiFormal.HeavyCore := by
  intro n _ ι I w f F c m hF hw η hη hcorr happrox
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

  have hsplit : (1 / (n : ℂ)) * ∑ x, w x * f x
      = (1 / (n : ℂ)) * ∑ x, w x * (f x - F x) + ∑ i ∈ I, c i * ft w (-(m i)) := by
    have h2 : ∑ i ∈ I, c i * ft w (-(m i)) = (1 / (n : ℂ)) * ∑ x, w x * F x := by
      simp_rw [hF, ft_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      simp only [neg_mul, neg_neg]
      ring
    rw [h2, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    ring

  have herr : ‖(1 / (n : ℂ)) * ∑ x, w x * (f x - F x)‖ ≤ η := by
    have hcs : (∑ x, ‖w x‖ * ‖f x - F x‖) ^ 2
        ≤ (∑ x : ZMod n, ‖w x‖ ^ 2) * ∑ x, ‖f x - F x‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    have hw2 : ∑ x : ZMod n, ‖w x‖ ^ 2 ≤ n := by
      calc ∑ x : ZMod n, ‖w x‖ ^ 2 ≤ ∑ _x : ZMod n, (1 : ℝ) :=
            sum_le_sum fun x _ => by
              have := hw x; have := norm_nonneg (w x); nlinarith
        _ = n := by simp [ZMod.card]
    have hd : ∑ x, ‖f x - F x‖ ^ 2 ≤ n * η ^ 2 := by
      have := happrox
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0] at this
      linarith
    have hA : (∑ x, ‖w x‖ * ‖f x - F x‖) ^ 2 ≤ (n * η) ^ 2 := by
      calc _ ≤ (∑ x : ZMod n, ‖w x‖ ^ 2) * ∑ x, ‖f x - F x‖ ^ 2 := hcs
        _ ≤ n * (n * η ^ 2) := by
            apply mul_le_mul hw2 hd (sum_nonneg fun _ _ => sq_nonneg _) hn0.le
        _ = (n * η) ^ 2 := by ring
    have hB : ∑ x, ‖w x‖ * ‖f x - F x‖ ≤ n * η :=
      abs_le_of_sq_le_sq' hA (by positivity) |>.2
    calc ‖(1 / (n : ℂ)) * ∑ x, w x * (f x - F x)‖
        ≤ (1 / (n : ℝ)) * ∑ x, ‖w x‖ * ‖f x - F x‖ := by
          rw [norm_mul]
          gcongr
          · simp
          · calc _ ≤ ∑ x, ‖w x * (f x - F x)‖ := norm_sum_le _ _
              _ = _ := by simp_rw [norm_mul]
      _ ≤ (1 / (n : ℝ)) * (n * η) := by gcongr
      _ = η := by field_simp

  have hmain : η ≤ ∑ i ∈ I, ‖c i‖ * ‖ft w (-(m i))‖ := by
    have h1 : 2 * η ≤ η + ‖∑ i ∈ I, c i * ft w (-(m i))‖ := by
      calc 2 * η ≤ ((1 / (n : ℂ)) * ∑ x, w x * f x).re := hcorr
        _ ≤ ‖(1 / (n : ℂ)) * ∑ x, w x * f x‖ := Complex.re_le_norm _
        _ ≤ ‖(1 / (n : ℂ)) * ∑ x, w x * (f x - F x)‖ + ‖∑ i ∈ I, c i * ft w (-(m i))‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ η + ‖∑ i ∈ I, c i * ft w (-(m i))‖ := by gcongr
    have h2 : ‖∑ i ∈ I, c i * ft w (-(m i))‖ ≤ ∑ i ∈ I, ‖c i‖ * ‖ft w (-(m i))‖ := by
      calc _ ≤ ∑ i ∈ I, ‖c i * ft w (-(m i))‖ := norm_sum_le _ _
        _ = _ := by simp_rw [norm_mul]
    linarith
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [hI] at hmain; linarith
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun i => ‖ft w (-(m i))‖) hI
  refine ⟨i, hi, ?_⟩
  calc η ≤ ∑ j ∈ I, ‖c j‖ * ‖ft w (-(m j))‖ := hmain
    _ ≤ ∑ j ∈ I, ‖c j‖ * ‖ft w (-(m i))‖ :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmax j hj) (norm_nonneg _)
    _ = (∑ j ∈ I, ‖c j‖) * ‖ft w (-(m i))‖ := by rw [sum_mul]
end KeyaiFormal.ProofsC44H
