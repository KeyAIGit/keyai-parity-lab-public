import KeyaiFormal.StatementsC44

/-! Bounds on the average of a product of signs in a prime residue field. -/

namespace KeyaiFormal

def JBalanceBound : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ B : ℕ, 1 ≤ B → 3 * (2 * B + 1) ^ 2 < n →
      ‖ft (JC lam) 0‖ ^ 2 ≤ (3 + Real.log (2 * (B : ℝ) + 1)) ^ 2 / (B : ℝ)

end KeyaiFormal
