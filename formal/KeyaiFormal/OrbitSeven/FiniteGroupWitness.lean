import KeyaiFormal.OrbitSeven.ResidualRank
import KeyaiFormal.OrbitSeven.MobiusMax
import KeyaiFormal.OrbitSeven.AugmentedQuotient

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- A joint witness for the two degree notions obtained from a quotient
of the augmented affine point products. The residual points may repeat
previous points within their own fibre, and one may be O. -/
theorem witness_of_augmented_quotient (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) {u v : W.Point} (uv : u≠v)
    (F : W.FunctionFieldˣ) (hp : BalancedFibres.Prescribes W a b ((1-(F:W.FunctionField))/(1+F)))
    (den : denominatorIdeal W (F:W.FunctionField) = pointIntegralIdeal W v * ∏ i,pointIntegralIdeal W (b i))
    (num : denominatorIdeal W (F:W.FunctionField)⁻¹ = pointIntegralIdeal W u * ∏ i,pointIntegralIdeal W (a i)) :
    ∃ Y : W.FunctionField, BalancedFibres.Prescribes W a b Y ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y (m+1) ∧
      Module.rank (IntermediateField.adjoin K {Y}) W.FunctionField ≤ ((m+1:ℕ):Cardinal) := by
  obtain ⟨eq,rank⟩ := residual_rank W h₁ h₂ h₃ a b ai bi az bz uv _ hp den num
  have e : max (affineLength W (F:W.FunctionField)) (affineLength W (F:W.FunctionField)⁻¹)=m+1 := eq
  have reg := regular_mobius_max W h₁ h₂ h₃ (F:W.FunctionField) F.ne_zero (e ▸ Nat.succ_pos m)
  dsimp only at reg
  rw [e] at reg
  rcases reg with hr | hr
  · exact ⟨_,hp,hr,rank⟩
  · exact ⟨_,prescribes_inv W hp,hr,by rwa [adjoin_inv_eq]⟩

/-- Without any lower bound on the number of rational points, every pair of
unequal sums admits a separator regular at O of exact affine polar length
m+1 and field degree at most m+1. -/
theorem unequal_sum_witness (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (sum : ∑ i,a i≠∑ i,b i) :
    ∃ Y : W.FunctionField, BalancedFibres.Prescribes W a b Y ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y (m+1) ∧
      Module.rank (IntermediateField.adjoin K {Y}) W.FunctionField ≤ ((m+1:ℕ):Cardinal) := by
  obtain ⟨u,v,hdis,hs⟩ := extend_unequal_sums_with_multiplicity a b ai bi az bz dis sum
  obtain ⟨f,den,num,hp⟩ := augmented_quotient W a b az bz u v hdis hs
  have uv : u≠v := by
    intro e
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hs
    simp only [Fin.cons_zero,Fin.cons_succ] at hs
    exact sum (add_left_cancel (e ▸ hs))
  exact witness_of_augmented_quotient W h₁ h₂ h₃ a b ai bi az bz uv f hp den num

end OrbitSeven.PrescribedDivisors
