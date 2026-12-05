import KeyaiFormal.OrbitSeven.NormalSumNecessity
import KeyaiFormal.OrbitSeven.UnequalSumUpper

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- When the affine ring is integrally closed, the minimum for the function-field
degree alone has the same dichotomy, without imposing regularity at infinity. -/
theorem normal_field_degree_minimum [IsIntegrallyClosed W.CoordinateRing]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [Infinite W.Point]
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point) (ai : Function.Injective a)
    (bi : Function.Injective b) (az : ∀ i, a i ≠ 0) (bz : ∀ i, b i ≠ 0)
    (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
       (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d := by
  classical
  split_ifs with eq
  · simpa only [Fintype.card_fin] using equal_sum_minimum W h₁ h₂ h₃ a b ai bi az bz dis eq d
  · constructor
    · rintro ⟨F,pres,bound⟩
      by_contra! small
      have md : d ≤ m := by omega
      apply eq
      apply sums_eq_of_sharp_rank_of_normal W h₁ h₂ h₃ a b ai bi az bz F pres
      rw [Fintype.card_fin]
      exact bound.trans (by exact_mod_cast md)
    · intro bound
      obtain ⟨F,pres,deg⟩ := one_extra_suffices W h₁ h₂ h₃ a b ai bi az bz dis
      exact ⟨F,pres,deg.trans (by exact_mod_cast bound)⟩

end OrbitSeven.PrescribedDivisors
