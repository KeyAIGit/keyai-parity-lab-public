import KeyaiFormal.OrbitSeven.EqualSumMinimum
import KeyaiFormal.OrbitSeven.ExtendFibres

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- One more point in each fibre suffices when the marked sums differ, if the
group of rational points is infinite. The result concerns function-field degree. -/
theorem one_extra_suffices (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    [Infinite W.Point] {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i, a i≠0) (bz : ∀ i, b i≠0) (dis : Disjoint (Set.range a) (Set.range b)) :
    ∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ ((m+1 : ℕ) : Cardinal) := by
  classical
  by_cases h : ∑ i, a i=∑ i, b i
  · apply (equal_sum_minimum W h₁ h₂ h₃ a b ai bi az bz dis h (m+1)).mpr
    simp
  · obtain ⟨u,v,au,bv,anu,bnv,d,e⟩ := extend_unequal_sums a b ai bi az bz dis h
    obtain ⟨F, val, deg⟩ := (equal_sum_minimum W h₁ h₂ h₃ _ _ au bv anu bnv d e (m+1)).mpr (by simp)
    exact ⟨F, ⟨fun i => val.1 i.succ, fun i => val.2 i.succ⟩, deg⟩

end OrbitSeven.PrescribedDivisors
