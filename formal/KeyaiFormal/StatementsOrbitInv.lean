import Mathlib

/-!
Statements on invariant functions and multiplicative characters.
-/

namespace KeyaiFormal

open Finset

/-- H10-P6 (Proposition 6). A function on `(ZMod n)ˣ` is invariant under multiplication by `u`
iff it is a linear combination of the Dirichlet characters `χ` with `χ u = 1`. -/
def InvariantCharSpan : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (u : (ZMod n)ˣ) (F : (ZMod n)ˣ → ℂ),
    (∀ k, F (u * k) = F k) ↔
      F ∈ Submodule.span ℂ
        (Set.range (fun χ : {χ : MulChar (ZMod n) ℂ // χ (u : ZMod n) = 1} =>
          fun k : (ZMod n)ˣ => χ.1 (k : ZMod n)))

/-- H10-P6o (Proposition 6, orders). For `n` prime, a Dirichlet character is trivial on `u` iff
its order divides `(n - 1) / orderOf u`. -/
def MulCharTrivialIff : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (u : (ZMod n)ˣ) (χ : MulChar (ZMod n) ℂ),
    χ (u : ZMod n) = 1 ↔ orderOf χ ∣ (n - 1) / orderOf u

/-- H10-P6d (the degenerate case `d = n - 1`). If `u` generates `(ZMod n)ˣ`, every function
invariant under multiplication by `u` is constant. -/
def InvariantConstOfFull : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (u : (ZMod n)ˣ), orderOf u = n - 1 →
    ∀ (β : Type) (F : (ZMod n)ˣ → β), (∀ k, F (u * k) = F k) → ∀ k k', F k = F k'

/-- H10-C3f (the orbit count behind the fibre bound `D ≥ d`). In a group of prime order `n`, a
function invariant under `Q ↦ [u]Q` has, through every non-zero point, a fibre of at least
`orderOf u` points. -/
def InvariantFibreCard : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (n : ℕ) [Fact n.Prime],
    Fintype.card A = n → ∀ (u : (ZMod n)ˣ) (β : Type) [DecidableEq β] (F : A → β),
      (∀ Q, F ((u : ZMod n).val • Q) = F Q) →
        ∀ Q : A, Q ≠ 0 → orderOf u ≤ (univ.filter (fun P => F P = F Q)).card

end KeyaiFormal
