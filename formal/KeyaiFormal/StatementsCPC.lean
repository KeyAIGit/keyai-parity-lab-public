import Mathlib

/-! Digit weights and support obstructions for cyclic convolution inverses. -/

namespace KeyaiFormal

open Finset

def cpcWt (m : ℕ) : ℕ := (Nat.digits 2 m).sum

def BinWeightTop : Prop :=
  ∀ n : ℕ, 1 ≤ n → cpcWt (2 ^ n - 1) = n ∧ cpcWt (2 ^ n - 2) = n - 1

def CyclicQuadInverseTop : Prop :=
  ∀ (K : Type) [Field K] (N : ℕ), 3 ≤ N →
    ∀ c₀ c₁ c₂ : K, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
    ∀ g : ZMod N → K,
      (∀ k : ZMod N, c₀ * g k + c₁ * g (k - 1) + c₂ * g (k - 2) = if k = 0 then 1 else 0) →
        g (-1) ≠ 0 ∨ g (-2) ≠ 0

def SliceInverseWeight : Prop :=
  ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
    ∀ σ h : ZMod (2 ^ n) × ZMod (2 ^ n) → K,
      (∀ k : ZMod (2 ^ n) × ZMod (2 ^ n),
          ∑ a : ZMod (2 ^ n) × ZMod (2 ^ n), σ a * h (k - a) = if k = 0 then 1 else 0) →
      (∀ i j : ZMod (2 ^ n), σ (i, j) ≠ 0 → i.val ≤ 2 ∧ j.val ≤ 2) →
      ∀ ξ : K, ξ ^ (2 ^ n) = 1 →
        ((∑ j : ZMod (2 ^ n), σ (1, j) * ξ ^ j.val) ≠ 0 ∨
          (∑ j : ZMod (2 ^ n), σ (2, j) * ξ ^ j.val) ≠ 0) →
        ∃ e f : ZMod (2 ^ n), h (e, f) ≠ 0 ∧ n - 1 ≤ cpcWt e.val + cpcWt f.val

end KeyaiFormal
