import Mathlib

/-! Parity signs, cubic-unit orbits and relabelling on an abstract residue group. -/

namespace KeyaiFormal

open Finset

def sgn {n : ℕ} (k : ZMod n) : ℤ := (-1) ^ k.val

def J {n : ℕ} (lam k : ZMod n) : ℤ := sgn (lam * k) * sgn (lam ^ 2 * k)

def g {n : ℕ} (lam k : ZMod n) : ℤ := sgn k * J lam k

def CarrySum : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, k ≠ 0 →
      k.val + (lam * k).val + (lam ^ 2 * k).val = n ∨
        k.val + (lam * k).val + (lam ^ 2 * k).val = 2 * n

def CarrySign : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, k ≠ 0 →
      g lam k = if k.val + (lam * k).val + (lam ^ 2 * k).val = n then -1 else 1

def JEven : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, J lam (-k) = J lam k

def GOdd : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, k ≠ 0 → g lam (-k) = - g lam k

def GInvariant : Prop :=
  ∀ (n : ℕ) (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, g lam (lam * k) = g lam k

def JOrbitProduct : Prop :=
  ∀ (n : ℕ) (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, J lam k * J lam (lam * k) * J lam (lam ^ 2 * k) = 1

def JBalance : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], n ≠ 2 → ∀ (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    3 * (∑ k ∈ (univ.erase (0 : ZMod n)), J lam k) =
      4 * (((univ.erase (0 : ZMod n)).filter
              (fun k => sgn k = sgn (lam * k) ∧ sgn (lam * k) = sgn (lam ^ 2 * k))).card : ℤ)
        - ((n : ℤ) - 1)

def Relabel : Prop :=
  ∀ (X : Type) [Fintype X] (sigma c b P : X → ℤ),
    (∀ x, c x = 1 ∨ c x = -1) → (∀ x, sigma x = c x * b x) →
      (univ.filter (fun x => c x * P x = sigma x)).card =
        (univ.filter (fun x => P x = b x)).card

end KeyaiFormal
