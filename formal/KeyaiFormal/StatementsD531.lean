import KeyaiFormal.StatementsC44
/-! Dilation of the discrete Fourier transform and a Parseval cardinality bound. -/

namespace KeyaiFormal

open Finset
def Dilation : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (f : ZMod n → ℂ) (k : ZMod n), k ≠ 0 →
    ∀ β : ZMod n, ft (fun x => f (k * x)) β = ft f (β * k⁻¹)
def HeavySetCard : Prop :=
  ∀ (n : ℕ) [NeZero n] (f : ZMod n → ℂ) (τ : ℝ),
    τ * ((univ.filter (fun β : ZMod n => τ ≤ ‖ft f β‖ ^ 2)).card : ℝ) ≤
      (1 / (n : ℝ)) * ∑ x : ZMod n, ‖f x‖ ^ 2
end KeyaiFormal
