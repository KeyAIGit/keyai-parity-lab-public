import KeyaiFormal.StatementsC44

/-! Norm divisibility and exclusion of zero in a finite frequency set. -/

namespace KeyaiFormal

def NormLemma : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ x y : ℤ, (x, y) ≠ (0, 0) → (x : ZMod n) + lam * (y : ZMod n) = 0 →
      (n : ℤ) ≤ x ^ 2 - x * y + y ^ 2

def ZeroNotInGammaJ : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ B : ℕ, 3 * (2 * B + 1) ^ 2 < n → (0 : ZMod n) ∉ GammaJ lam B

end KeyaiFormal
