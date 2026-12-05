import KeyaiFormal.StatementsC44

/-! Finite character-sum bounds under explicit cancellation hypotheses. -/

namespace KeyaiFormal

open Finset

noncomputable def eChar {m : ℕ} (x : ZMod m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ))

noncomputable def twistedSum {n p : ℕ} [NeZero n] (V : ZMod n → ZMod p) (a : ZMod p) (α : ZMod n) : ℂ :=
  ∑ k ∈ (univ.erase (0 : ZMod n)), eChar (a * V k) * eChar (α * k)

def WeilTransfer : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p] (V : ZMod n → ZMod p) (b : ZMod p → ℂ)
    (T : ZMod n → ℂ) (C : ℝ),
    (∀ a : ZMod p, a ≠ 0 → ∀ α : ZMod n, ‖twistedSum V a α‖ ≤ C) →
      ‖∑ k ∈ (univ.erase (0 : ZMod n)), b (V k) * T k‖ ≤
        ‖ft b 0‖ * ‖∑ k ∈ (univ.erase (0 : ZMod n)), T k‖ +
          C * (∑ a ∈ (univ.erase (0 : ZMod p)), ‖ft b a‖) * (∑ α : ZMod n, ‖ft T α‖)

def WeilTransferLsb : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p] [Fact n.Prime] [Fact p.Prime], n ≠ 2 → p ≠ 2 →
    ∀ V : ZMod n → ZMod p,
      (∀ a : ZMod p, a ≠ 0 → ∀ α : ZMod n, ‖twistedSum V a α‖ ≤ 2 * Real.sqrt p) →
        ‖∑ k ∈ (univ.erase (0 : ZMod n)), sigmaC (V k) * sigmaC k‖ ≤
          2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n)

end KeyaiFormal
