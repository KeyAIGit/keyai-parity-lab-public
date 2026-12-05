import KeyaiFormal.OrbitSeven.UnbalancedRank
import KeyaiFormal.OrbitSeven.ResidualSupports
import KeyaiFormal.OrbitSeven.EqualSumNecessity
import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- Both marked values of the Möbius transform force transcendence of the
original fraction, even if a residue or a denominator vanishes at infinity. -/
theorem transcendental_from_prescribed_mobius {m : ℕ} [NeZero m]
    (a b : Fin m → W.Point) (F : W.FunctionField)
    (hp : BalancedFibres.Prescribes W a b ((1-F)/(1+F))) : Transcendental K F := by
  let Y := (1-F)/(1+F)
  let i : Fin m := 0
  have hn := ne_one_of_minus_value W (hp.2 i)
  have ht : Transcendental K Y := FreeFibreLower.transcendental_of_value W Y 1 (a i) (hp.1 i)
    (by simpa only [map_one] using hn)
  intro hA
  apply ht
  let C := algebraicClosure K W.FunctionField
  have hf : F ∈ C := mem_algebraicClosure_iff.mpr hA
  exact mem_algebraicClosure_iff.mp (C.div_mem (C.sub_mem C.one_mem hf) (C.add_mem C.one_mem hf))

/-- The maximum affine length is exactly m+1 if the extra points differ.
In particular a residual at O on one side contributes zero to that side
and the nonzero residual on the other side still contributes one. -/
theorem residual_rank (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) {u v : W.Point} (uv : u≠v)
    (F : W.FunctionField) (hp : BalancedFibres.Prescribes W a b ((1-F)/(1+F)))
    (den : denominatorIdeal W F = pointIntegralIdeal W v * ∏ i,pointIntegralIdeal W (b i))
    (num : denominatorIdeal W F⁻¹ = pointIntegralIdeal W u * ∏ i,pointIntegralIdeal W (a i)) :
    max (polarLength W F) (polarLength W F⁻¹) = m+1 ∧
      Module.rank (IntermediateField.adjoin K {(1-F)/(1+F)}) W.FunctionField ≤ ((m+1:ℕ):Cardinal) := by
  letI : CharZero W.FunctionField := charZero_of_injective_algebraMap (algebraMap K W.FunctionField).injective
  have dn : polarLength W F = m + (if v=0 then 0 else 1) := by
    have h := (PointJets.augmented_ideal_power_length W b bi bz v 1).2
    rw [pow_one,mul_one,←den] at h
    exact h
  have nn : polarLength W F⁻¹ = m + (if u=0 then 0 else 1) := by
    have h := (PointJets.augmented_ideal_power_length W a ai az u 1).2
    rw [pow_one,mul_one,←num] at h
    exact h
  have e : max (polarLength W F) (polarLength W F⁻¹)=m+1 := by
    rw [dn,nn]
    by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp_all
  have sq := PointJets.augmented_ideal_power_length W b bi bz v 2
  rw [←den,←dn] at sq
  letI := sq.1
  have ht := transcendental_from_prescribed_mobius W a b F hp
  have fn : 1+F≠0 := by
    intro bad
    have ng : F= -1 := by linear_combination bad
    exact ht (ng ▸ isAlgebraic_one.neg)
  refine ⟨e,?_⟩
  rw [mobius_adjoin F fn,←e]
  exact rank_le_max_affine_lengths W h₁ h₂ h₃ F ht ((sq.2.trans (Nat.mul_comm ..)).le)

end OrbitSeven.PrescribedDivisors
