import KeyaiFormal.ProofsZeta
import KeyaiFormal.ProofsCT

/-! Conditional upper bounds for three elliptic-curve character sums. -/

namespace KeyaiFormal

open Finset WeierstrassCurve

def ZetaLsbTransfer : Prop :=
  ∀ (p n : ℕ) [NeZero p] [NeZero n] [Fact p.Prime] [Fact n.Prime], p ≠ 2 → n ≠ 2 → p ≠ n →
    ∀ (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] [W.IsShortNF] [Fintype W.toAffine.Point],
      Fintype.card W.toAffine.Point = n → ∀ G : W.toAffine.Point, G ≠ 0 →
      (∀ a : ZMod p, a ≠ 0 → ∀ α : ZMod n,
        ‖twistedSum (fun k : ZMod n => zetaE W (k.val • G)) a α‖ ≤ 2 * Real.sqrt p) →
      ‖∑ k ∈ univ.erase (0 : ZMod n), sigmaC (zetaE W (k.val • G)) * sigmaC k‖ ≤
          2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n) ∧
      (∀ lam : ZMod n,
        ‖∑ k ∈ univ.erase (0 : ZMod n), sigmaC (zetaE W (k.val • G)) * JC lam k‖ ≤
          ((n : ℝ) - 1) / p + 2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n) ^ 2) ∧
      (∀ lam : ZMod n, lam ^ 2 + lam + 1 = 0 →
        ‖∑ k ∈ univ.erase (0 : ZMod n), sigmaC (zetaE W (k.val • G)) * (g lam k : ℂ)‖ ≤
          2 * Real.sqrt p * (2 + Real.log p) * (2 + Real.log n) ^ 3)

end KeyaiFormal

namespace KeyaiFormal.ProofsZeta

theorem zetaLsbTransfer : KeyaiFormal.ZetaLsbTransfer := by
  intro p n _ _ _ _ hp2 hn2 _ W _ _ _ _ G _ hT
  exact ⟨ProofsWT.weilTransferLsb n p hn2 hp2 _ hT,
    fun lam => ProofsCT.weilTransferLsbJ n p hn2 hp2 lam _ hT,
    fun lam hlam => ProofsCT.weilTransferLsbG n p hn2 hp2 lam hlam _ hT⟩

end KeyaiFormal.ProofsZeta
