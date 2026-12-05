import KeyaiFormal.Statements
import KeyaiFormal.StatementsK

/-! Symmetric windows on cyclic groups and bounds on reflected finite sums. -/

namespace KeyaiFormal

open Finset

noncomputable def windowW (n : ℕ) (c : ℤ) : Finset (ZMod n) :=
  if 0 < c then (Icc (1 : ℤ) (2 * c)).image (fun m : ℤ => (m : ZMod n))
  else (Icc (2 * c) (-1)).image (fun m : ℤ => (m : ZMod n))

def WindowShape : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ c : ℤ, 2 * |c| < n →
    (windowW n c).card = 2 * c.natAbs ∧ (0 : ZMod n) ∉ windowW n c ∧
    (c ≠ 0 → (c : ZMod n) ∈ windowW n c) ∧
    ∀ k : ZMod n, k ≠ 0 → k ∉ windowW n c →
      ((2 * c : ℤ) : ZMod n) - k ≠ 0 ∧ ((2 * c : ℤ) : ZMod n) - k ∉ windowW n c ∧
        sgn (((2 * c : ℤ) : ZMod n) - k) = - sgn k

def WindowLaw : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ c : ℤ, 2 * |c| < n → ∀ F : ZMod n → ℂ,
    (∑ k ∈ univ.erase (0 : ZMod n), F k * (sgn k : ℂ) =
      ∑ k ∈ windowW n c, F k * (sgn k : ℂ) +
        (1 / 2 : ℂ) * ∑ k ∈ (univ.erase (0 : ZMod n)) \ windowW n c,
          (sgn k : ℂ) * (F k - F (((2 * c : ℤ) : ZMod n) - k))) ∧
    ((∀ k, ‖F k‖ ≤ 1) →
      ‖∑ k ∈ univ.erase (0 : ZMod n), F k * (sgn k : ℂ)‖ ≤
        (((windowW n c).filter (fun k => F k ≠ 0)).card : ℝ) +
          (1 / 2 : ℝ) * ∑ k ∈ (univ.erase (0 : ZMod n)) \ windowW n c,
            ‖F k - F (((2 * c : ℤ) : ZMod n) - k)‖)

def WindowRefined : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ c : ℤ, c ≠ 0 → 2 * |c| < n → ∀ F : ZMod n → ℂ,
    (∀ k, ‖F k‖ ≤ 1) → F (c : ZMod n) = 0 →
    (∀ k : ZMod n, k ≠ 0 → k ∉ windowW n c → F (((2 * c : ℤ) : ZMod n) - k) = F k) →
      ‖∑ k ∈ univ.erase (0 : ZMod n), F k * (sgn k : ℂ)‖ ≤ 2 * |(c : ℝ)| - 1

def WindowX : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (G : W.toAffine.Point)
    (n : ℕ) [NeZero n], Odd n → addOrderOf G = n → ∀ r : ℤ, r ≠ 0 → 2 * |r| < n →
    ∀ Φ : K → ℂ, (∀ t, ‖Φ t‖ ≤ 1) →
      ‖∑ k ∈ univ.erase (0 : ZMod n), xFeature W Φ 0 (k.val • G + r • G) * (sgn k : ℂ)‖ ≤
        2 * |(r : ℝ)| - 1

end KeyaiFormal
