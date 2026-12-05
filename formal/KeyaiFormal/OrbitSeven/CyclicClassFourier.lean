import KeyaiFormal.ProofsWT
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open Finset KeyaiFormal
namespace OrbitSeven.CyclicClassFourier
variable {d : ℕ} [NeZero d]

/-- The accepted classes of an arbitrary Boolean rule on a cyclic quotient. -/
def classMark (S : Finset (ZMod d)) (k : ZMod d) : ℂ := if k∈S then 1 else 0

def density (S : Finset (ZMod d)) : ℝ := (S.card:ℝ)/d

private theorem at_zero (S : Finset (ZMod d)) : ft (classMark S) 0 = (S.card:ℂ)/d := by
  rw [ProofsC44.ft_eq]
  simp [classMark,div_eq_mul_inv,mul_comm]

/-- Exact nonzero-frequency Fourier energy of a Boolean subset, in the
normalized convention of the published Parseval theorem. -/
theorem class_energy (S : Finset (ZMod d)) :
    (∑ j∈univ.erase (0:ZMod d), ‖ft (classMark S) j‖^2) = density S*(1-density S) := by
  have source : (∑ x : ZMod d, ‖classMark S x‖^2) = (S.card:ℝ) := by
    calc _ = ∑ x : ZMod d, (if x∈S then 1 else 0 : ℝ) := by
           apply sum_congr rfl
           intro x _
           by_cases h : x∈S <;> simp [classMark,h]
         _ = _ := by simp
  have a := ProofsC44.parseval (classMark S)
  rw [source,←sum_erase_add univ _ (mem_univ (0:ZMod d)),at_zero,norm_div,
    Complex.norm_natCast,Complex.norm_natCast] at a
  unfold density
  rw [one_div,←div_eq_inv_mul] at a
  nlinarith

/-- Density-sensitive bound, uniform in the subset. The square roots use
the number of nonzero frequencies, including zero such frequencies at d=1. -/
theorem class_mass (S : Finset (ZMod d)) :
    (∑ j∈univ.erase (0:ZMod d), ‖ft (classMark S) j‖) ≤
      Real.sqrt (((d:ℝ)-1)*density S*(1-density S)) ∧
    Real.sqrt (((d:ℝ)-1)*density S*(1-density S)) ≤ Real.sqrt ((d:ℝ)-1)/2 := by
  have one : 1≤d := Nat.pos_of_ne_zero (NeZero.ne d)
  have pos : 0≤(d:ℝ)-1 := by exact_mod_cast (show (1:ℝ)≤d by exact_mod_cast one) |> sub_nonneg.mpr
  have c : ((univ.erase (0:ZMod d)).card:ℝ)=(d:ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub one,Nat.cast_one]
  constructor
  · apply Real.le_sqrt_of_sq_le
    have cs := sq_sum_le_card_mul_sum_sq (s:=univ.erase (0:ZMod d)) (f:=fun j => ‖ft (classMark S) j‖)
    rw [c,class_energy] at cs
    linarith
  · calc
      _ ≤ Real.sqrt (((d:ℝ)-1) * (1/4)) := by
        apply Real.sqrt_le_sqrt
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (density S-1/2)]) pos
      _ = _ := by rw [Real.sqrt_mul pos,Real.sqrt_div (by positivity : (0:ℝ)≤1)]; norm_num; ring

/-- Conditional transfer for arbitrary subsets of cyclic classes. The
twisted character-sum estimate is needed only at nontrivial characters. -/
theorem class_transfer {n : ℕ} [NeZero n] (odd : Odd n) (V : ZMod n → ZMod d)
    (S : Finset (ZMod d)) (C : ℝ) (nonneg : 0≤C)
    (mixed : ∀ a : ZMod d, a≠0 → ∀ h : ZMod n, ‖twistedSum V a h‖ ≤ C) :
    ‖∑ k∈univ.erase (0:ZMod n), classMark S (V k) * sigmaC k‖ ≤
      C * Real.sqrt (((d:ℝ)-1)*density S*(1-density S)) * (2+Real.log n) := by
  have key := ProofsWT.weilTransfer n d V (classMark S) sigmaC C mixed
  rw [ProofsWT.sum_sigma_erase odd,norm_zero,mul_zero,zero_add] at key
  have non : 0 ≤ ∑ j ∈ univ.erase (0:ZMod d), ‖ft (classMark S) j‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have normtotal : 0 ≤ ∑ j : ZMod n, ‖ft sigmaC j‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  exact key.trans (mul_le_mul (mul_le_mul_of_nonneg_left (class_mass S).1 nonneg)
    (ProofsWT.sum_ft_sigma_le odd) normtotal (mul_nonneg nonneg (Real.sqrt_nonneg _)))

end OrbitSeven.CyclicClassFourier
