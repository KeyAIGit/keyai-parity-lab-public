import KeyaiFormal.OrbitSeven.EqualSumRank
import KeyaiFormal.OrbitSeven.DoublePointLength

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace OrbitSeven.PrescribedDivisors
open FreePole

private theorem mobius_adjoin {K M : Type*} [Field K] [Field M] [CharZero M] [Algebra K M]
    (f : M) (h : 1+f≠0) : IntermediateField.adjoin K {(1-f)/(1+f)} = IntermediateField.adjoin K {f} := by
  let g := (1-f)/(1+f)
  have t : 1+g≠0 := by
    intro e
    have zz : (2:M)=0 := by dsimp [g] at e; field_simp at e; linear_combination e
    exact two_ne_zero zz
  have flip : (1-g)/(1+g)=f := by
    apply (div_eq_iff t).mpr
    dsimp [g]
    field_simp
    ring
  have mem (u : M) : (1-u)/(1+u) ∈ IntermediateField.adjoin K {u} := by
    let A := IntermediateField.adjoin K {u}
    have h' := IntermediateField.mem_adjoin_simple_self K u
    exact A.div_mem (A.sub_mem A.one_mem h') (A.add_mem A.one_mem h')
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem f))
  · apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    change f ∈ IntermediateField.adjoin K {g}
    exact (congrArg (fun z : M => z ∈ IntermediateField.adjoin K {g}) flip).mp (mem g)

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

/-- For two disjoint nonempty reduced affine divisors with the same number
of rational points AND the same group sum, the least extension degree of
a rational function taking the values +1 and -1 there is their cardinality. -/
theorem equal_sum_minimum (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i,a i≠0) (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (h : ∑ i,a i=∑ i,b i) (d : ℕ) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
      Fintype.card ι ≤ d := by
  classical
  letI : CharZero W.FunctionField := charZero_of_injective_algebraMap (algebraMap K W.FunctionField).injective
  let i := Classical.choice (inferInstance : Nonempty ι)
  constructor
  · rintro ⟨F,val,rank⟩
    let e := (Fintype.equivFin ι).symm
    have ncon : F ≠ algebraMap K W.FunctionField 1 := by
      intro he
      have h' := val.2 i
      rw [he] at h'
      cases e : b i with
      | zero => exact bz i e
      | some x y p => rw [e] at h'; have bad := finite_value_unique W h' (at_const W p (1:K)); norm_num at bad
    have low := fibre_card_le_rank W (fun j => a (e j)) (ai.comp e.injective) (fun j => az _)
      F 1 (fun j => val.1 _) ncon
    exact_mod_cast low.trans rank
  · intro bound
    obtain ⟨f,den,num,hp⟩ := relative_quotient W a b az bz dis h
    let F : W.FunctionField := f
    have fz : F≠0 := f.ne_zero
    have val : HasFiniteValue W F 0 (a i) := by
      apply zero_of_denominator_ideals W (az i) F fz
      · rw [show denominatorIdeal W F=_ from den]
        exact avoid_product W _ _ (az i) bz (Set.disjoint_left.mp dis (Set.mem_range_self _))
      · rw [show denominatorIdeal W F⁻¹=_ from num]; exact product_le_factor W a i
    have ht := FreeFibreLower.transcendental_of_value W F 0 (a i) val (by simpa only [map_zero] using fz)
    have oneplus : 1+F≠0 := by
      intro e
      have k : F = -1 := by linear_combination e
      exact ht (k ▸ (isAlgebraic_one.neg))
    have size := point_squares_length W b bi bz
    rw [←den] at size
    haveI : Module.Finite K (W.CoordinateRing ⧸ (denominatorIdeal W F)^2) := size.1
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective W.CoordinateRing F
    have hv' := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have de := balanced_degrees W a b ai bi az bz f den num u v hv' he
    have upper := rank_of_square_colength W h₁ h₂ h₃ F ht _ size.2.le u v hv' he de
    refine ⟨(1-F)/(1+F),hp,?_⟩
    rw [mobius_adjoin F oneplus]
    exact upper.trans (by exact_mod_cast bound)

end OrbitSeven.PrescribedDivisors
