import Mathlib

/-! Normalized discrete Fourier transform and concentration of a sign product. -/

namespace KeyaiFormal

open Finset

noncomputable def ft {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (β : ZMod n) : ℂ :=
  (1 / (n : ℂ)) * ∑ k : ZMod n,
    f k * Complex.exp (-2 * Real.pi * Complex.I * ((β.val * k.val : ℕ) : ℂ) / (n : ℂ))

noncomputable def sigmaC {n : ℕ} (k : ZMod n) : ℂ := (-1 : ℂ) ^ k.val

noncomputable def JC {n : ℕ} (lam k : ZMod n) : ℂ := sigmaC (lam * k) * sigmaC (lam ^ 2 * k)

def hC (n : ℕ) : ZMod n := (((n + 1) / 2 : ℕ) : ZMod n)

noncomputable def window (B : ℕ) : Finset ℤ := Icc (-(B : ℤ)) (B : ℤ)

noncomputable def GammaJ {n : ℕ} (lam : ZMod n) (B : ℕ) : Finset (ZMod n) :=
  ((window B) ×ˢ (window B)).image
    (fun p => lam * (hC n + (p.1 : ZMod n)) + lam ^ 2 * (hC n + (p.2 : ZMod n)))

noncomputable def L1low (n : ℕ) [NeZero n] (B : ℕ) : ℝ :=
  ∑ t ∈ window B, ‖ft (sigmaC (n := n)) (hC n + (t : ZMod n))‖

def JConcentration : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ B : ℕ, 1 ≤ B →
      (∑ γ ∈ (univ \ GammaJ lam B), ‖ft (JC lam) γ‖ ^ 2) ≤ (1 + L1low n B) ^ 2 / (B : ℝ)

end KeyaiFormal
