import Mathlib

/-! Discrete Fourier coefficients of the alternating sign sequence. -/

namespace KeyaiFormal

open Finset

noncomputable def sigmaHat (n : ℕ) (a : ℤ) : ℂ :=
  (1 / (n : ℂ)) * ∑ k ∈ range n,
    ((-1 : ℂ) ^ k) * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (k : ℂ) / (n : ℂ))

def SigmaHatClosedForm : Prop :=
  ∀ (n : ℕ), Odd n → ∀ a : ℤ,
    ‖sigmaHat n a‖ = 1 / ((n : ℝ) * |Real.cos (Real.pi * (a : ℝ) / (n : ℝ))|)

def SigmaTail : Prop :=
  ∀ (n : ℕ), Odd n → ∀ B : ℕ, 1 ≤ B →
    (∑ t ∈ Icc (B + 1) ((n - 1) / 2),
        (‖sigmaHat n (((n + 1) / 2 : ℕ) + (t : ℤ))‖ ^ 2 +
         ‖sigmaHat n (((n + 1) / 2 : ℕ) - (t : ℤ))‖ ^ 2)) ≤ 1 / (B : ℝ)

end KeyaiFormal
