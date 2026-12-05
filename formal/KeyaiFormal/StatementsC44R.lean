import KeyaiFormal.Statements
import KeyaiFormal.StatementsC44
/-! Cardinality bounds for frequency sets from lattice arguments and Parseval. -/

namespace KeyaiFormal

open Finset
def GammaJCard : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 → ∀ B : ℕ,
    (GammaJ lam B).card ≤ (2 * B + 1) ^ 2 ∧
      (12 * B ^ 2 < n → (GammaJ lam B).card = (2 * B + 1) ^ 2)

def HeavySetSmall : Prop :=
  ∀ (n : ℕ) [NeZero n] (w : ZMod n → ℂ), (∀ x, ‖w x‖ ≤ 1) → ∀ τ : ℝ, 0 < τ →
    τ * ((univ.filter (fun β : ZMod n => τ ≤ ‖ft w β‖ ^ 2)).card : ℝ) ≤ 1

end KeyaiFormal
