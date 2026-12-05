import KeyaiFormal.Statements
import KeyaiFormal.StatementsWT

/-! Fourier transfer estimates, conditional on the stated bounds on twisted sums. -/

namespace KeyaiFormal

open Finset

def CharTransfer : Prop :=
  ∀ (n : ℕ) [NeZero n] (F T : ZMod n → ℂ) (C : ℝ),
    (∀ α : ZMod n, ‖∑ k ∈ univ.erase (0 : ZMod n), F k * eChar (α * k)‖ ≤ C) →
      ‖∑ k ∈ univ.erase (0 : ZMod n), F k * T k‖ ≤ C * ∑ α : ZMod n, ‖ft T α‖

def L1JBound : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ lam : ZMod n,
    ∑ γ : ZMod n, ‖ft (JC lam) γ‖ ≤ (2 + Real.log n) ^ 2

def L1GBound : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ lam : ZMod n,
    ∑ γ : ZMod n, ‖ft (fun k => (g lam k : ℂ)) γ‖ ≤ (2 + Real.log n) ^ 3

def WeilTransferLsbJ : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p] [Fact n.Prime] [Fact p.Prime], n ≠ 2 → p ≠ 2 →
    ∀ (lam : ZMod n) (V : ZMod n → ZMod p),
      (∀ a : ZMod p, a ≠ 0 → ∀ α : ZMod n, ‖twistedSum V a α‖ ≤ 2 * Real.sqrt p) →
        ‖∑ k ∈ univ.erase (0 : ZMod n), sigmaC (V k) * JC lam k‖ ≤
          ((n : ℝ) - 1) / p + 2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n) ^ 2

def WeilTransferLsbG : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p] [Fact n.Prime] [Fact p.Prime], n ≠ 2 → p ≠ 2 →
    ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 → ∀ V : ZMod n → ZMod p,
      (∀ a : ZMod p, a ≠ 0 → ∀ α : ZMod n, ‖twistedSum V a α‖ ≤ 2 * Real.sqrt p) →
        ‖∑ k ∈ univ.erase (0 : ZMod n), sigmaC (V k) * (g lam k : ℂ)‖ ≤
          2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n) ^ 3

end KeyaiFormal
