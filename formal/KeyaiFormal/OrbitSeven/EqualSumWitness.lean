import KeyaiFormal.OrbitSeven.EqualSumMinimum
import KeyaiFormal.OrbitSeven.MobiusLength

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole

private theorem adjoin_inv_eq {K M : Type*} [Field K] [Field M] [Algebra K M] (z : M) :
    IntermediateField.adjoin K {z⁻¹} = IntermediateField.adjoin K {z} := by
  have h (t : M) : IntermediateField.adjoin K {t⁻¹} ≤ IntermediateField.adjoin K {t} :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      ((IntermediateField.adjoin K {t}).inv_mem (IntermediateField.mem_adjoin_simple_self K t)))
  apply le_antisymm (h z)
  simpa only [inv_inv] using h z⁻¹

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- A single meromorphic function witnesses both sharp degrees over the base
field: its field-extension rank is m, its affine polar length is m, and it
extends as a regular germ at infinity. The common group sum may be nonzero. -/
theorem equal_sum_sharp_witness (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (h : ∑ i,a i=∑ i,b i) :
    ∃ Y : W.FunctionField, BalancedFibres.Prescribes W a b Y ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y (Fintype.card ι) ∧
      Module.rank (IntermediateField.adjoin K {Y}) W.FunctionField = (Fintype.card ι : Cardinal) := by
  classical
  letI : CharZero W.FunctionField := charZero_of_injective_algebraMap (algebraMap K W.FunctionField).injective
  let i := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨f,den,num,hp⟩ := relative_quotient W a b az bz dis h
  let F : W.FunctionField := f
  have fz : F≠0 := f.ne_zero
  have val : HasFiniteValue W F 0 (a i) := by
    apply zero_of_denominator_ideals W (az i) F fz
    · rw [show denominatorIdeal W F=_ from den]
      exact avoid_product W _ _ (az i) bz (Set.disjoint_left.mp dis (Set.mem_range_self _))
    · rw [show denominatorIdeal W F⁻¹=_ from num]
      exact product_le_factor W a i
  have ht := FreeFibreLower.transcendental_of_value W F 0 (a i) val (by simpa only [map_zero] using fz)
  have oneplus : 1+F≠0 := by
    intro e
    have k : F = -1 := by linear_combination e
    exact ht (k ▸ isAlgebraic_one.neg)
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  have vn := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have de := balanced_degrees W a b ai bi az bz f den num u v vn he
  have size := point_squares_length W b bi bz
  rw [←den] at size
  haveI : Module.Finite K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2) := size.1
  have upper := rank_of_square_colength W h₁ h₂ h₃ F ht _ size.2.le u v vn he de
  have len : Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F)=Fintype.card ι := by
    rw [show denominatorIdeal W F=_ from den,(quotientProductEquiv W b bi bz).toLinearEquiv.finrank_eq]
    exact Module.finrank_fintype_fun_eq_card K
  have reg := regular_mobius_choice W h₁ h₂ h₃ F _ Fintype.card_pos len u v vn he de
  let G := (1-F)/(1+F)
  have gle : Module.rank (IntermediateField.adjoin K {G}) W.FunctionField ≤ (Fintype.card ι : Cardinal) := by
    dsimp only [G]
    rwa [mobius_adjoin F oneplus]
  obtain ⟨Y,yp,yr,yu⟩ : ∃ Y, BalancedFibres.Prescribes W a b Y ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y (Fintype.card ι) ∧
      Module.rank (IntermediateField.adjoin K {Y}) W.FunctionField ≤ (Fintype.card ι : Cardinal) := by
    rcases reg with rg|rg
    · exact ⟨G,hp,rg,gle⟩
    · exact ⟨G⁻¹,prescribes_inv W hp,rg,(adjoin_inv_eq (K:=K) G).symm ▸ gle⟩
  refine ⟨Y,yp,yr,le_antisymm yu ?_⟩
  have ncon : Y≠algebraMap K W.FunctionField 1 := by
    intro eq
    have h' := yp.2 i
    rw [eq] at h'
    cases e : b i with
    | zero => exact bz i e
    | some x y p =>
      rw [e] at h'
      have bad := finite_value_unique W h' (at_const W p (1:K))
      norm_num at bad
  let e := (Fintype.equivFin ι).symm
  exact fibre_card_le_rank W (fun j => a (e j)) (ai.comp e.injective)
    (fun j => az _) Y 1 (fun j => yp.1 _) ncon

end OrbitSeven.PrescribedDivisors
