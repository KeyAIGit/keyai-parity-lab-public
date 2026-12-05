import KeyaiFormal.Statements
/-! Relabelling signs with exceptional inputs and comparing square roots over a field. -/

namespace KeyaiFormal

open Finset

def relabelPred {X : Type*} (c : X → Option ℤ) (P : X → ℤ) (x : X) : ℤ :=
  match c x with
  | some v => v * P x
  | none => 1

def RelabelDefect : Prop :=
  ∀ (X : Type) [Fintype X] (sigma b : X → ℤ) (c : X → Option ℤ) (Ω : Finset X),
    (∀ x v, c x = some v → v = 1 ∨ v = -1) →
    (∀ x, x ∉ Ω → ∃ v, c x = some v ∧ sigma x = v * b x) →
    ∀ (P : X → ℤ) (ε δ : ℝ), (Ω.card : ℝ) ≤ δ * Fintype.card X →
      ((1 / 2 + ε) * Fintype.card X ≤ ((univ.filter (fun x => P x = b x)).card : ℝ) →
        (1 / 2 + (ε - δ)) * Fintype.card X ≤
          ((univ.filter (fun x => relabelPred c P x = sigma x)).card : ℝ)) ∧
      ((1 / 2 + ε) * Fintype.card X ≤ ((univ.filter (fun x => P x = sigma x)).card : ℝ) →
        (1 / 2 + (ε - δ)) * Fintype.card X ≤
          ((univ.filter (fun x => relabelPred c P x = b x)).card : ℝ)) ∧
      (Ω = ∅ →
        (univ.filter (fun x => relabelPred c P x = sigma x)).card =
            (univ.filter (fun x => P x = b x)).card ∧
          (univ.filter (fun x => relabelPred c P x = b x)).card =
            (univ.filter (fun x => P x = sigma x)).card)

def SqrtBranch : Prop :=
  ∀ (K : Type) [Field K] (M R s s' : K), R ≠ 0 → M ^ 2 = R → s ^ 2 = R → s' ^ 2 = R →
    (M / s = 1 ∨ M / s = -1) ∧ (s / s' = 1 ∨ s / s' = -1) ∧ M / s' = M / s * (s / s')

end KeyaiFormal
