import KeyaiFormal.OrbitSeven.FiniteGroupWitness
import KeyaiFormal.OrbitSeven.SmoothFieldDichotomy
import KeyaiFormal.OrbitSeven.PolarLengthClassification

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- A finite rational point group, even a very small one, is allowed.
The optimal affine length is attained by a function regular at the identity. -/
theorem unrestricted_polar_length {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
      (if ∑ i, a i = ∑ i, b i then m else m+1) ≤ d := by
  classical
  constructor
  · rintro ⟨F,k,p,r,kd⟩
    have lower := free_length_lower W h₁ h₂ h₃ a ai az F k r
      (ne_one_of_minus_value W (p.2 0)) p.1
    rw [Fintype.card_fin] at lower
    split_ifs with eq
    · omega
    · by_contra! bad
      have same : k = Fintype.card (Fin m) := by simpa using (show k=m by omega)
      exact eq (sums_eq_of_sharp_polar_length W h₁ h₂ h₃ a b ai bi az bz F (same ▸ r) p)
  · split_ifs with eq
    · intro bound
      obtain ⟨F,p,r,_⟩ := equal_sum_sharp_witness W h₁ h₂ h₃ a b ai bi az bz dis eq
      exact ⟨F,m,p,by simpa only [Fintype.card_fin] using r,bound⟩
    · intro bound
      obtain ⟨F,p,r,_⟩ := unequal_sum_witness W h₁ h₂ h₃ a b ai bi az bz dis eq
      exact ⟨F,m+1,p,r,bound⟩

/-- On the smooth model a single function realizes both minima, over the
given base field, without any assumption on the rational point group size. -/
theorem simultaneous_minimum [W.IsElliptic] {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) :
    let k := if ∑ i, a i = ∑ i, b i then m else m+1
    ∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField = (k:Cardinal) := by
  classical
  dsimp only
  split_ifs with eq
  · simpa only [Fintype.card_fin] using equal_sum_sharp_witness W h₁ h₂ h₃ a b ai bi az bz dis eq
  · obtain ⟨F,p,r,ub⟩ := unequal_sum_witness W h₁ h₂ h₃ a b ai bi az bz dis eq
    refine ⟨F,p,r,le_antisymm ub ?_⟩
    by_contra! small
    have low : Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (m:Cardinal) := by
      exact Cardinal.lt_natCast_add_one_iff.mp (by simpa only [Nat.cast_add_one] using small)
    exact eq ((smooth_sharp_degree_iff W h₁ h₂ h₃ a b ai bi az bz dis).mp ⟨F,p,low⟩)

include h₁ h₂ h₃ in
/-- Minimum unrestricted function-field degree, valid for every size of E(K). -/
theorem unrestricted_field_degree [W.IsElliptic] {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
      (if ∑ i, a i = ∑ i, b i then m else m+1) ≤ d := by
  classical
  constructor
  · rintro ⟨F,p,ub⟩
    have nc : F ≠ algebraMap K _ 1 := by
      simpa only [map_one] using ne_one_of_minus_value W (p.2 0)
    have lower := (fibre_card_le_rank W a ai az F 1 p.1 nc).trans ub
    have md : m ≤ d := by exact_mod_cast lower
    split_ifs with eq
    · exact md
    · by_contra! bad
      have e : d=m := by omega
      exact eq ((smooth_sharp_degree_iff W h₁ h₂ h₃ a b ai bi az bz dis).mp ⟨F,p,e ▸ ub⟩)
  · intro hd
    obtain ⟨F,p,_,r⟩ := simultaneous_minimum W h₁ h₂ h₃ a b ai bi az bz dis
    exact ⟨F,p,r.le.trans (by exact_mod_cast hd)⟩

end OrbitSeven.PrescribedDivisors
