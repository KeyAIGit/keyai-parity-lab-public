import KeyaiFormal.Statements
import KeyaiFormal.StatementsC44
/-! Finite sawtooth functions and the error of Fourier truncation. -/

namespace KeyaiFormal

open Finset

def g0 {n : ℕ} (lam k : ZMod n) : ℤ := if k = 0 then 0 else g lam k

noncomputable def rhoC {n : ℕ} (k : ZMod n) : ℂ :=
  if k = 0 then 0 else (2 * (k.val : ℂ) - n) / n

noncomputable def gIndex (K : ℕ) : Finset (ℕ × ℤ) :=
  range 3 ×ˢ (window K).erase 0

noncomputable def GammaG {n : ℕ} (lam : ZMod n) (K : ℕ) : Finset (ZMod n) :=
  (gIndex K).image (fun p => lam ^ p.1 * (p.2 : ZMod n))

noncomputable def UK {n : ℕ} [NeZero n] (lam : ZMod n) (K : ℕ) (x : ZMod n) : ℂ :=
  ∑ p ∈ gIndex K,
    ft (rhoC (n := n)) (p.2 : ZMod n) * ZMod.stdAddChar (lam ^ p.1 * (p.2 : ZMod n) * x)

noncomputable def LambdaG (n : ℕ) [NeZero n] (K : ℕ) : ℝ :=
  ∑ p ∈ gIndex K, ‖ft (rhoC (n := n)) (p.2 : ZMod n)‖

noncomputable def DG {n : ℕ} [NeZero n] (lam : ZMod n) (K : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ x : ZMod n, ‖(g0 lam x : ℂ) - UK lam K x‖ ^ 2

noncomputable def RG (n K : ℕ) : ℝ := (Real.sqrt (4 * (n : ℝ) - 3 * (K : ℝ) ^ 2) - K) / 2

def GSawtooth : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ k : ZMod n, (g0 lam k : ℂ) = rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k)

def L1G0Sharp : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∑ γ : ZMod n, ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ≤
        6 / Real.pi * (harmonic ((n - 1) / 2) : ℝ) ∧
      ∑ γ : ZMod n, ‖ft (fun k => (g lam k : ℂ)) γ‖ ≤
        6 / Real.pi * (harmonic ((n - 1) / 2) : ℝ) + 1

def GammaGCard : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 → ∀ K : ℕ,
    (GammaG lam K).card ≤ 6 * K ∧ (3 * K ^ 2 < n → (GammaG lam K).card = 6 * K)

def ZeroNotInGammaG : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ K : ℕ, 2 * K + 1 ≤ n → (0 : ZMod n) ∉ GammaG lam K

def LambdaGBound : Prop :=
  ∀ (n : ℕ) [NeZero n] (K : ℕ), 2 * K + 1 ≤ n →
    LambdaG n K ≤ 6 / Real.pi * (harmonic K : ℝ)

def GApprox : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ K : ℕ, 1 ≤ K → 2 * K + 1 ≤ n →
      DG lam K < 18 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2))

def GApproxSharp : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ K : ℕ, 1 ≤ K → 3 * K ^ 2 < n →
      DG lam K < 6 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) + 2 / (n : ℝ) +
        24 / Real.pi ^ 2 * (harmonic K : ℝ) / RG n K

def GConcentration : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ K : ℕ, 1 ≤ K → 2 * K + 1 ≤ n →
      (∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2) <
          18 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) ∧
        (∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g lam k : ℂ)) γ‖ ^ 2) <
          18 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) + 1 / (n : ℝ)

def GTailLower : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ K : ℕ, 1 ≤ K → 3 * K ^ 2 < n →
      6 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1) - 2 / ((n : ℝ) + 1)) - 24 / (Real.pi ^ 2 * (n : ℝ)) -
          24 / Real.pi ^ 2 * ((harmonic K : ℝ) / RG n K + (K : ℝ) / RG n K ^ 2) ≤
        ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2

end KeyaiFormal
