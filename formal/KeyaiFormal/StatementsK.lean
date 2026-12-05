import KeyaiFormal.Statements

/-! Vanishing correlations of even and odd functions, including coordinate symmetry. -/

namespace KeyaiFormal

open Finset

def xFeature {K : Type*} [Field K] (W : WeierstrassCurve K) (Φ : K → ℂ) (c0 : ℂ) :
    W.toAffine.Point → ℂ
  | .zero => c0
  | .some x _ _ => Φ x

def ParityMismatchZero : Prop :=
  ∀ (n : ℕ) [NeZero n], Odd n → ∀ (F T : ZMod n → ℂ),
    (∀ k, F (-k) = F k) → (∀ k, k ≠ 0 → T (-k) = -T k) →
      ∑ k ∈ univ.erase (0 : ZMod n), F k * T k = 0

def EvenFeatureZero : Prop :=
  ∀ (A : Type) [AddCommGroup A] (G : A) (n : ℕ) [Fact n.Prime], n ≠ 2 → addOrderOf G = n →
    ∀ Φ : A → ℂ, (∀ P, Φ (-P) = Φ P) →
      (∑ k ∈ univ.erase (0 : ZMod n), Φ (k.val • G) * (sgn k : ℂ)) = 0 ∧
      (∀ lam : ZMod n, lam ^ 2 + lam + 1 = 0 →
        ∑ k ∈ univ.erase (0 : ZMod n), Φ (k.val • G) * (g lam k : ℂ) = 0) ∧
      (n % 4 = 3 →
        ∑ k ∈ univ.erase (0 : ZMod n), Φ (k.val • G) * (legendreSym n (k.val : ℤ) : ℂ) = 0)

def OddFeatureZero : Prop :=
  ∀ (A : Type) [AddCommGroup A] (G : A) (n : ℕ) [Fact n.Prime], n ≠ 2 → addOrderOf G = n →
    ∀ Ψ : A → ℂ, (∀ P, P ≠ -P → Ψ (-P) = -Ψ P) →
      (∀ lam : ZMod n, lam ^ 2 + lam + 1 = 0 →
        ∑ k ∈ univ.erase (0 : ZMod n), Ψ (k.val • G) * (J lam k : ℂ) = 0) ∧
      (n % 4 = 1 →
        ∑ k ∈ univ.erase (0 : ZMod n), Ψ (k.val • G) * (legendreSym n (k.val : ℤ) : ℂ) = 0)

def XOnlyZero : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (G : W.toAffine.Point)
    (n : ℕ) [Fact n.Prime], n ≠ 2 → addOrderOf G = n → ∀ (Φ : K → ℂ) (c0 : ℂ),
      (∑ k ∈ univ.erase (0 : ZMod n), xFeature W Φ c0 (k.val • G) * (sgn k : ℂ)) = 0 ∧
      (∀ lam : ZMod n, lam ^ 2 + lam + 1 = 0 →
        ∑ k ∈ univ.erase (0 : ZMod n), xFeature W Φ c0 (k.val • G) * (g lam k : ℂ) = 0) ∧
      (n % 4 = 3 →
        ∑ k ∈ univ.erase (0 : ZMod n),
          xFeature W Φ c0 (k.val • G) * (legendreSym n (k.val : ℤ) : ℂ) = 0)

end KeyaiFormal
