import KeyaiFormal.StatementsC44

/-! Harmonic upper bounds for the finite Fourier spectrum. -/

namespace KeyaiFormal

open Finset

def L1lowBound : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ B : ℕ, 2 * B + 1 ≤ n →
    L1low n B ≤ 2 + Real.log (2 * (B : ℝ) + 1)

def JConcentrationExplicit : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ B : ℕ, 1 ≤ B → 2 * B + 1 ≤ n →
      (∑ γ ∈ (univ \ GammaJ lam B), ‖ft (JC lam) γ‖ ^ 2) ≤
        (3 + Real.log (2 * (B : ℝ) + 1)) ^ 2 / (B : ℝ)

end KeyaiFormal
