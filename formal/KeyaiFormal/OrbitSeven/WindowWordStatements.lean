import KeyaiFormal.OrbitSeven.WindowWordAgreement

namespace OrbitSeven
open StandardOrder IntervalParameters RectangleTransfer
private instance orderNonzero : NeZero n := ⟨by decide⟩
private instance fieldNonzero : NeZero p := ⟨by decide⟩

/-- Acceptance type for two independently positioned width-32 windows.
The readout uses canonical quotients and remainders explicitly. -/
def SpectralWindow32Agreement : Prop :=
  ∀ (X Y : ZMod n → ZMod p) (sx sy : ℕ), sx≤224 → sy≤224 →
    (∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j : ZMod n, ‖moment X Y a b j‖ ≤ 4*Real.sqrt p) →
    ∀ dec : ZMod (2^32) × ZMod (2^32) → Bool,
    let h := (CubicOrbitAgreement.hits (fun k => dec
      (((((X k).val / 2^sx) % 2^32 : ℕ) : ZMod (2^32)),
       ((((Y k).val / 2^sy) % 2^32 : ℕ) : ZMod (2^32)))) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^45 ∧ (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^45

/-- Acceptance type for the two width-64 low words, expressed as the
ordinary remainders modulo 2^64. -/
def SpectralLow64Agreement : Prop :=
  ∀ (X Y : ZMod n → ZMod p),
    (∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j : ZMod n, ‖moment X Y a b j‖ ≤ 4*Real.sqrt p) →
    ∀ dec : ZMod (2^64) × ZMod (2^64) → Bool,
    let h := (CubicOrbitAgreement.hits (fun k => dec
      (((((X k).val / 2^0) % 2^64 : ℕ) : ZMod (2^64)),
       ((((Y k).val / 2^0) % 2^64 : ℕ) : ZMod (2^64)))) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^34 ∧ (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^34

end OrbitSeven
