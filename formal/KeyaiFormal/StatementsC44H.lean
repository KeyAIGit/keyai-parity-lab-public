import KeyaiFormal.Statements
import KeyaiFormal.StatementsC44

/-! A correlation bound for approximation by a finite trigonometric sum. -/

namespace KeyaiFormal

open Finset

def HeavyCore : Prop :=
  ∀ (n : ℕ) [NeZero n] (ι : Type) (I : Finset ι) (w f F : ZMod n → ℂ) (c : ι → ℂ)
    (m : ι → ZMod n),
    (∀ x, F x = ∑ i ∈ I, c i * ZMod.stdAddChar (m i * x)) → (∀ x, ‖w x‖ ≤ 1) →
    ∀ η : ℝ, 0 < η → 2 * η ≤ ((1 / (n : ℂ)) * ∑ x, w x * f x).re →
      (1 / (n : ℝ)) * ∑ x, ‖f x - F x‖ ^ 2 ≤ η ^ 2 →
        ∃ i ∈ I, η ≤ (∑ j ∈ I, ‖c j‖) * ‖ft w (-(m i))‖

end KeyaiFormal
