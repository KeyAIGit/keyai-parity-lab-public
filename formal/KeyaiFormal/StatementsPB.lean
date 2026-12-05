import KeyaiFormal.Statements
/-! A probability bound for the majority of independent uniform draws. -/

namespace KeyaiFormal

open Finset
def MajorityVote : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (good : Ω → Prop) [DecidablePred good] (δ : ℝ),
    0 ≤ δ → (1 / 2 + δ) * (Fintype.card Ω : ℝ) ≤ ((univ.filter good).card : ℝ) →
    ∀ m : ℕ,
      ((univ.filter (fun s : Fin m → Ω =>
          2 * (univ.filter (fun i => good (s i))).card ≤ m)).card : ℝ) /
        (Fintype.card (Fin m → Ω) : ℝ) ≤ Real.exp (-2 * (m : ℝ) * δ ^ 2)
end KeyaiFormal
