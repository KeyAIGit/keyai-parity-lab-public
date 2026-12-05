import KeyaiFormal.OrbitSeven.EqualSumWitness
import KeyaiFormal.OrbitSeven.EqualSumNecessity
import KeyaiFormal.OrbitSeven.NormalPolarBound

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- For a normal affine coordinate ring, two full prescribed fibres of
size m force equality of their group sums from the field-rank bound alone.
The invertible change of target which fixes both labels takes care of O. -/
theorem sums_eq_of_sharp_rank_of_normal [IsIntegrallyClosed W.CoordinateRing]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → W.Point) (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (F : W.FunctionField)
    (hp : BalancedFibres.Prescribes W a b F)
    (rank : Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (Fintype.card ι:Cardinal)) :
    ∑ i,a i = ∑ i,b i := by
  classical
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let i := Classical.choice (inferInstance : Nonempty ι)
  have from_reg (z : W.FunctionField) (v : BalancedFibres.Prescribes W a b z)
      (r : Module.rank (IntermediateField.adjoin K {z}) W.FunctionField ≤ (Fintype.card ι : Cardinal))
      (u w : W.CoordinateRing) (wn : w≠0) (he : φ u/φ w=z)
      (le : (Algebra.norm K[X] u).natDegree ≤ (Algebra.norm K[X] w).natDegree) :
      ∑ j,a j=∑ j,b j := by
    obtain ⟨g,eq,hu⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ wn le
    have nz : φ w≠0 := fun e => wn (IsFractionRing.injective _ W.FunctionField (e.trans (map_zero φ).symm))
    let k := Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W z)
    have reg : RegularAtInfinityWithPoleLength W h₁ h₂ h₃ z k :=
      ⟨rfl,g,u,w,wn,hu,(div_eq_iff nz).mp he,eq⟩
    have low := free_length_lower W h₁ h₂ h₃ a ai az z k reg (ne_one_of_minus_value W (v.2 i)) v.1
    have hi : k ≤ Fintype.card ι := by exact_mod_cast (affine_length_le_rank_of_normal W z).trans r
    exact sums_eq_of_sharp_polar_length W h₁ h₂ h₃ a b ai bi az bz z ((hi.antisymm low) ▸ reg) v
  obtain ⟨u,v,hv,frac⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  have vn := mem_nonZeroDivisors_iff_ne_zero.mp hv
  by_cases qr : (Algebra.norm K[X] u).natDegree ≤ (Algebra.norm K[X] v).natDegree
  · exact from_reg F hp rank u v vn frac qr
  have un : u≠0 := by
    rintro rfl
    rw [map_zero,zero_div] at frac
    have k := hp.1 i
    rw [←frac] at k
    cases e : a i with
    | zero => exact az i e
    | some x y p =>
      rw [e,←map_zero (algebraMap K W.FunctionField)] at k
      have imp := finite_value_unique W k (at_const W p (0:K))
      exact one_ne_zero imp
  have inv : φ v/φ u=F⁻¹ := by rw [←frac,inv_div]
  exact from_reg F⁻¹ (prescribes_inv W hp) (by rwa [adjoin_inv_eq F]) v u un inv (le_of_not_ge qr)

end OrbitSeven.PrescribedDivisors
