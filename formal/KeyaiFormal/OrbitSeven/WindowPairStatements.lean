import KeyaiFormal.OrbitSeven.WindowPairAgreement

namespace OrbitSeven
open WindowPairAgreement RectangleTransfer

private instance stdN : NeZero StandardOrder.n := ⟨by decide⟩
private instance stdP : NeZero IntervalParameters.p := ⟨by decide⟩

/-- Two independently positioned 32-bit windows. The only cancellation
assumption is the raw elliptic character estimate at nonzero field frequency
pairs. Both full and punctured excesses are relative to their own baselines. -/
def StandardPairWindow32Agreement : Prop :=
  ∀ (X Y : ZMod StandardOrder.n → ZMod IntervalParameters.p) (sx sy : ℕ),
    sx≤224 → sy≤224 →
    (∀ a b : ZMod IntervalParameters.p, a≠0 ∨ b≠0 → ∀ j : ZMod StandardOrder.n,
      ‖moment X Y a b j‖ ≤ 4*Real.sqrt IntervalParameters.p) →
    ∀ d : (Fin (2^32) × Fin (2^32)) → Bool,
    let S (k : ZMod StandardOrder.n) : Fin (2^32) × Fin (2^32) :=
      (⟨(X k).val / 2^sx % 2^32, Nat.mod_lt _ (by decide)⟩,
       ⟨(Y k).val / 2^sy % 2^32, Nat.mod_lt _ (by decide)⟩)
    let h := (CubicOrbitAgreement.hits (d ∘ S) : ℝ)
    h/((StandardOrder.n:ℝ)-1)-1/2 < 1/(2:ℝ)^19 ∧
      (h+1)/(StandardOrder.n:ℝ)-((StandardOrder.n:ℝ)+1)/(2*(StandardOrder.n:ℝ)) <
        1/(2:ℝ)^19

end OrbitSeven
