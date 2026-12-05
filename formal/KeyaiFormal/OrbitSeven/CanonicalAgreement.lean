import KeyaiFormal.OrbitSeven.FiniteFieldFibre
import KeyaiFormal.OrbitSeven.PoleGrowth
import KeyaiFormal.OrbitSeven.CanonicalCircuitLower
import KeyaiFormal.OrbitSeven.PuncturedParity
import KeyaiFormal.OrbitSeven.SmoothAffineNormality
import KeyaiFormal.OrbitSeven.NormalPolarBound

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven.CanonicalAgreement
open FreePole InfinityChart InfinityFibre PuncturedParity RationalCircuit
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

def correctSlots {m : ℕ} (p : Fin m → W.Point) (F : W.FunctionField) (r : K) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i => HasFiniteValue W F r (p i)

private theorem matched {m : ℕ} (p : Fin m → W.Point) (F : W.FunctionField) (r : K)
    (i : correctSlots W p F r) : HasFiniteValue W F r (p i.val) := by
  classical exact (Finset.mem_filter.mp i.property).2

def punctured (G : W.Point) (m : ℕ) (F : W.FunctionField) : ℕ :=
  (correctSlots W (evenPoint G : Fin m → _) F 1).card + (correctSlots W (oddPoint G : Fin m → _) F (-1)).card

variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Any absent finite value (including a pole) gets zero credit. -/
def full (G : W.Point) (m : ℕ) (F : W.FunctionField) : ℕ := by
  classical exact punctured W G m F + if HasResidueAtInfinity W h₁ h₂ h₃ F 1 then 1 else 0

private theorem affine_matches_rank {m : ℕ} (p : Fin m → W.Point) (hi : Function.Injective p)
    (hn : ∀ i,p i≠0) (F : W.FunctionField) (r : K) (nc : F≠algebraMap K _ r)
    {d : ℕ} (dim : Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) :
    (correctSlots W p F r).card ≤ d := by
  let S := correctSlots W p F r
  let e := (Fintype.equivFin S).symm
  let q : Fin (Fintype.card S) → W.Point := fun i => p (e i).val
  have inj : Function.Injective q := hi.comp (Subtype.val_injective.comp e.injective)
  have bound := fibre_card_le_rank_any_field W q inj (fun i => hn _) F r (fun i => matched W p F r (e i)) nc
  have b : Fintype.card S ≤ d := Nat.cast_le.mp (bound.trans dim)
  simpa [S] using b

/-- Average-case control in counts. The origin contributes by its true
local-ring residue when correct. All affine subgroup marks were defined by
the canonical representatives 1 through 2m. -/
theorem full_le_twice_degree [W.IsElliptic] (h2 : (2:K)≠0)
    (G : W.Point) {m : ℕ} (hm : 0<m) (order : addOrderOf G=2*m+1)
    (F : W.FunctionField) (np : F≠1) (nn : F≠ -1)
    {d : ℕ} (dim : Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) :
    full W h₁ h₂ h₃ G m F ≤ 2*d := by
  classical
  obtain ⟨ei,oi,ez,oz,_,_⟩ := punctured_families G order hm
  have nb := affine_matches_rank W (oddPoint G) oi oz F (-1) (by simpa using nn) dim
  unfold full punctured
  by_cases ho : HasResidueAtInfinity W h₁ h₂ h₃ F 1
  · rw [if_pos ho]
    let p := (evenPoint G : Fin m → W.Point)
    let S := correctSlots W p F 1
    have b := one_fibre_plus_origin_le W h₁ h₂ h₃ h2 (fun i:S => p i.val)
      (ei.comp Subtype.val_injective) (fun i => ez _) F np ho (matched W p F 1)
    haveI := QuadraticNormality.smooth_affine_normal_of_two_ne_zero W h2 h₁ h₂ h₃
    have deg : affineLength W F ≤ d := Nat.cast_le.mp ((PrescribedDivisors.affine_length_le_rank_of_normal W F).trans dim)
    have eb : (correctSlots W (evenPoint G : Fin m → _) F 1).card+1 ≤ d := by simpa [p,S] using b.trans deg
    omega
  · rw [if_neg ho]
    have eb := affine_matches_rank W (evenPoint G) ei ez F 1 (by simpa using np) dim
    omega

theorem punctured_le_twice_degree (G : W.Point) {m : ℕ} (hm : 0<m)
    (order : addOrderOf G=2*m+1) (F : W.FunctionField) (np : F≠1) (nn : F≠ -1)
    {d : ℕ} (dim : Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) :
    punctured W G m F ≤ 2*d := by
  obtain ⟨ei,oi,ez,oz,_,_⟩ := punctured_families G order hm
  have n := affine_matches_rank W (oddPoint G) oi oz F (-1) (by simpa using nn) dim
  have e := affine_matches_rank W (evenPoint G) ei ez F 1 (by simpa using np) dim
  unfold punctured
  omega

/-- For a coordinate expression, the growth estimate and the fibre bound give
a cap on the number of correct raw field values without any decoding. -/
theorem full_le_of_depth [W.IsElliptic] (h2 : (2:K)≠0)
    (G : W.Point) {m : ℕ} (hm : 0<m) (order : addOrderOf G=2*m+1)
    (F : W.FunctionField) (np : F≠1) (nn : F≠ -1) {t : ℕ}
    (expr : AtDepth W t F) : full W h₁ h₂ h₃ G m F ≤ 6*2^t := by
  classical
  by_cases ht : Transcendental K F
  · obtain ⟨a,b,bn,repr,au,bu⟩ := presentation_of_depth W h₁ h₂ h₃ h2 expr
    have dim := PoleGrowth.rank_ratio_le_of_two_ne_zero W h₁ h₂ h₃ h2 bn (3*2^t) au bu (repr.symm ▸ ht)
    rw [repr] at dim
    have b := full_le_twice_degree W h₁ h₂ h₃ h2 G hm order F np nn dim
    omega
  · have none {r : K} (p : Fin m → W.Point) (neq : F≠algebraMap K _ r) :
        correctSlots W p F r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact ht (FreeFibreLower.transcendental_of_value W F r (p i) (matched W p F r ⟨i,hi⟩) neq)
    have ep := none (evenPoint G) (r:=1) (by simpa using np)
    have op := none (oddPoint G) (r:=-1) (by simpa using nn)
    unfold full punctured
    rw [ep,op,Finset.card_empty,zero_add,zero_add]
    have pos : 0<2^t := pow_pos (by decide) _
    split <;> omega

private theorem scalar_slots {m : ℕ} (p : Fin m → W.Point) (pn : ∀ i,p i≠0) (c r : K) :
    (correctSlots W p (algebraMap K _ c) r).card = if c=r then m else 0 := by
  classical
  have h (i : Fin m) : HasFiniteValue W (algebraMap K _ c) r (p i) ↔ c=r := by
    cases e : p i with
    | zero => exact (pn i e).elim
    | some _ _ pt =>
      exact ⟨fun v => finite_value_unique W (at_const W pt c) v,fun eq => eq ▸ at_const W pt c⟩
  unfold correctSlots
  simp only [h]
  split <;> simp_all

/-- The balanced punctured baseline, including the zero function and all
constants outside the two sign values. -/
theorem punctured_constant (G : W.Point) {m : ℕ} (hm : 0<m) (order : addOrderOf G=2*m+1) (c : K) :
    punctured W G m (algebraMap K _ c) =
      (if c=1 then m else 0) + (if c= -1 then m else 0) := by
  obtain ⟨_,_,ez,oz,_,_⟩ := punctured_families G order hm
  exact congrArg₂ (·+·) (scalar_slots W _ ez c 1) (scalar_slots W _ oz c (-1))

omit [DecidableEq K] in
private theorem scalar_origin (c : K) :
    HasResidueAtInfinity W h₁ h₂ h₃ (algebraMap K _ c) 1 ↔ c=1 := by
  let ρ := restrictAffine W h₁ h₂ h₃
  let γ := (toGerm W.a₄ W.a₆).comp MvPolynomial.C
  let ι := incl W.a₄ W.a₆
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let ψ := algebraMap K W.CoordinateRing
  have sc : ρ (ψ c) = ι (γ c) := by
    change restrictAffine W h₁ h₂ h₃ (CoordinateRing.mk W (C (C c)))=_
    simp only [restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,coe_eval₂RingHom]
    rfl
  constructor
  · rintro ⟨g,a,b,_,ub,field,ov,res⟩
    have ae : a=ψ c*b := IsFractionRing.injective W.CoordinateRing W.FunctionField (by
      rw [map_mul,←IsScalarTower.algebraMap_apply,field])
    change ι g * ρ b = ρ a at ov
    rw [ae,map_mul,sc] at ov
    have inj : Function.Injective ι := IsLocalization.injective (R:=Germ W.a₄ W.a₆)
      (M:=Submonoid.powers (param W.a₄ W.a₆)) (Outside W.a₄ W.a₆)
      (Submonoid.powers_le.mpr (parameter_regular W.a₄ W.a₆))
    have eq : g=γ c := inj (ub.mul_right_cancel ov)
    let κ := (IsLocalRing.residue (Germ W.a₄ W.a₆)).comp γ
    apply κ.injective
    rw [map_one]
    change IsLocalRing.residue _ (γ c)=1
    rwa [←eq]
  · rintro rfl
    refine ⟨1,1,1,one_ne_zero,?_,?_,?_,map_one _⟩
    · rw [map_one]; exact isUnit_one
    · simp only [map_one,one_mul]
    · simp only [map_one,one_mul]

/-- On all 2m+1 marks, the constant +1 has m+1 matches, the constant
−1 has m, and every other constant, including zero in odd characteristic,
has no matches. -/
theorem full_constant (G : W.Point) {m : ℕ} (hm : 0<m) (order : addOrderOf G=2*m+1) (c : K) :
    full W h₁ h₂ h₃ G m (algebraMap K _ c) =
      (if c=1 then m+1 else 0) + (if c= -1 then m else 0) := by
  classical
  unfold full
  rw [punctured_constant W G hm order c]
  simp only [scalar_origin W h₁ h₂ h₃ c]
  by_cases e : c=1
  · simp [e]; omega
  · simp [e]

end OrbitSeven.CanonicalAgreement
