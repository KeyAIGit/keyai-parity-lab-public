import Mathlib

/-! Eisenstein norms, fractions and reindexing finite sums. -/

namespace KeyaiFormal

open Finset

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

def eisMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eisRed {n : ℕ} (lam : ZMod n) (x : ℤ × ℤ) : ZMod n :=
  (x.1 : ZMod n) + (x.2 : ZMod n) * lam

def eisAct {A : Type*} [AddCommGroup A] (φ : A → A) (x : ℤ × ℤ) (Q : A) : A :=
  x.1 • Q + x.2 • φ Q

def SubstSum : Prop :=
  ∀ (A : Type) [Fintype A] (mα mβ mr : A → A), Function.Bijective mα →
    (∀ Q, mr (mα Q) = mβ Q) → ∀ F₁ F₂ W : A → ℂ,
      ∑ Q, F₁ Q * F₂ (mr Q) * W Q = ∑ Q, F₁ (mα Q) * F₂ (mβ Q) * W (mα Q)

def EisActRed : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ), Fintype.card A = n →
    ∀ (φ : A → A) (lam : ZMod n), (∀ Q, φ Q = lam.val • Q) →
      ∀ (x : ℤ × ℤ) (Q : A), eisAct φ x Q = (eisRed lam x).val • Q

def EisActBij : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ) [Fact n.Prime], Fintype.card A = n →
    ∀ (φ : A → A) (lam : ZMod n), (∀ Q, φ Q = lam.val • Q) →
      ∀ x : ℤ × ℤ, eisRed lam x ≠ 0 → Function.Bijective (eisAct φ x)

def TwoDilateSubst : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] (n : ℕ) [Fact n.Prime], Fintype.card A = n →
    ∀ (φ : A → A) (lam : ZMod n), (∀ Q, φ Q = lam.val • Q) →
      ∀ (α β : ℤ × ℤ) (r : ZMod n), eisRed lam α ≠ 0 → eisRed lam β = r * eisRed lam α →
        ∀ F₁ F₂ W : A → ℂ,
          ∑ Q, F₁ Q * F₂ (r.val • Q) * W Q =
            ∑ Q, F₁ (eisAct φ α Q) * F₂ (eisAct φ β Q) * W (eisAct φ α Q)

def EisNormIdeal : Prop :=
  ∀ (n : ℕ) (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ x : ℤ × ℤ, eisRed lam x = 0 →
      (n : ℤ) ∣ eisNorm x.1 x.2 ∧ (eisNorm x.1 x.2 < n → x = 0)

def EisFracInj : Prop :=
  ∀ (n : ℕ) (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ (r : ZMod n) (h : ℤ) (α β α' β' : ℤ × ℤ),
      eisRed lam β = r * eisRed lam α → eisRed lam β' = r * eisRed lam α' →
      eisNorm α.1 α.2 ≤ h → eisNorm β.1 β.2 ≤ h →
      eisNorm α'.1 α'.2 ≤ h → eisNorm β'.1 β'.2 ≤ h →
      4 * h ^ 2 < n → eisMul α β' = eisMul α' β

end KeyaiFormal
