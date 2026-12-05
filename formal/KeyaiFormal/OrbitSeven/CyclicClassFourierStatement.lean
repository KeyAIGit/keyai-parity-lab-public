import KeyaiFormal.StatementsWT

open Finset KeyaiFormal
namespace OrbitSeven

/-- Fourier mass of a Boolean subset of a cyclic quotient. The indicator and
the density are specified independently of the implementing proof. -/
def CyclicSubsetMassBound : Prop :=
  ∀ {d : ℕ} [NeZero d] (S : Finset (ZMod d)),
    let b : ZMod d → ℂ := fun x => if x∈S then 1 else 0
    let α : ℝ := (S.card:ℝ)/d
    (∑ j∈univ.erase (0:ZMod d), ‖ft b j‖) ≤ Real.sqrt (((d:ℝ)-1)*α*(1-α)) ∧
    Real.sqrt (((d:ℝ)-1)*α*(1-α)) ≤ Real.sqrt ((d:ℝ)-1)/2

/-- Correlation after passage to the quotient, conditional on an explicit
mixed-character estimate for each nontrivial quotient frequency. -/
def CyclicSubsetTransferBound : Prop :=
  ∀ {d : ℕ} [NeZero d] {n : ℕ} [NeZero n], Odd n → ∀ (V : ZMod n → ZMod d)
    (S : Finset (ZMod d)) (C : ℝ), 0≤C →
    (∀ a : ZMod d, a≠0 → ∀ h : ZMod n, ‖twistedSum V a h‖ ≤ C) →
    let b : ZMod d → ℂ := fun x => if x∈S then 1 else 0
    let α : ℝ := (S.card:ℝ)/d
    ‖∑ k∈univ.erase (0:ZMod n), b (V k) * sigmaC k‖ ≤
      C * Real.sqrt (((d:ℝ)-1)*α*(1-α)) * (2+Real.log n)

end OrbitSeven
