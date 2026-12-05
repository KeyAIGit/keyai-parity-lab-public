import KeyaiFormal.OrbitSeven.SmoothAffineNormality
import KeyaiFormal.OrbitSeven.NormalFieldDichotomy

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K) [W.IsElliptic]

/-- A degree-m separator exists exactly for equal group sums. This applies
also when the rational point group is finite. -/
theorem smooth_sharp_degree_iff (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point) (ai : Function.Injective a)
    (bi : Function.Injective b) (az : ∀ i, a i ≠ 0) (bz : ∀ i, b i ≠ 0)
    (dis : Disjoint (Set.range a) (Set.range b)) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (m:Cardinal)) ↔
      ∑ i,a i=∑ i,b i := by
  letI := QuadraticNormality.smooth_affine_normal W h₁ h₂ h₃
  constructor
  · rintro ⟨F,hp,hr⟩
    apply sums_eq_of_sharp_rank_of_normal W h₁ h₂ h₃ a b ai bi az bz F hp
    simpa only [Fintype.card_fin] using hr
  · intro eq
    exact (equal_sum_minimum W h₁ h₂ h₃ a b ai bi az bz dis eq m).mpr (by simp)

/-- Over an infinite rational point group, the field-degree minimum for two
disjoint sets is m for equal sums and m+1 otherwise. Smoothness discharges
the normality obligation on the actual short Weierstrass coordinate ring. -/
theorem smooth_field_degree_minimum (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [Infinite W.Point]
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point) (ai : Function.Injective a)
    (bi : Function.Injective b) (az : ∀ i, a i ≠ 0) (bz : ∀ i, b i ≠ 0)
    (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
       Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
       (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d := by
  letI := QuadraticNormality.smooth_affine_normal W h₁ h₂ h₃
  exact normal_field_degree_minimum W h₁ h₂ h₃ a b ai bi az bz dis d

end OrbitSeven.PrescribedDivisors
