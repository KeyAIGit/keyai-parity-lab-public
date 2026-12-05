import KeyaiFormal.OrbitSeven.PoleLoci
import Mathlib.FieldTheory.IsAlgClosed.Basic

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
universe u

/-- Count subgroups by the pole threshold itself, using only the mark, the
    separation predicate and the group law in the statement. -/
def GeometricPoleCounts : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
    (W : Affine K) [W.IsElliptic] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0),
    W.j=0 →
    (linesAtMinimum W h₁ h₂ h₃ 3).ncard = 2 ∧
    (linesAtMinimum W h₁ h₂ h₃ 7).ncard = 6 ∧
    ({H : AddSubgroup W.Point | ∃ P, addOrderOf P = 7 ∧ H = AddSubgroup.zmultiples P} :
      Set (AddSubgroup W.Point)).ncard = 8 ∧
    ({P : W.Point | (7:ℕ) • P = 0} : Set W.Point).ncard = 49

end OrbitSeven
