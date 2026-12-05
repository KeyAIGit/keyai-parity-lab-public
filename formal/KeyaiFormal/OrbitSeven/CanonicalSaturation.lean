import KeyaiFormal.OrbitSeven.CanonicalExactLower
import KeyaiFormal.OrbitSeven.PuncturedParity
import KeyaiFormal.OrbitSeven.EqualSumNecessity
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.InfinityFibre
open InfinityChart FreePole PuncturedParity

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

omit [DecidableEq K] in
private theorem norm_degree_le_of_germ (h2 : (2:K)≠0) {a b : W.CoordinateRing}
    (hb : b≠0) (z : Germ W.a₄ W.a₆)
    (ov : incl _ _ z * restrictAffine W h₁ h₂ h₃ b=restrictAffine W h₁ h₂ h₃ a) :
    (Algebra.norm K[X] a).natDegree ≤ (Algebra.norm K[X] b).natDegree := by
  by_cases ha : a=0
  · rw [(Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr ha,natDegree_zero]; exact Nat.zero_le _
  obtain ⟨u,eg⟩ := infinity_scaled_unit_of_two_ne_zero W h₁ h₂ h₃ h2 hb
  let d := (Algebra.norm K[X] b).natDegree
  have hp : HasPoleAtMost W h₁ h₂ h₃ a d := ⟨z*u,by rw [map_mul,eg,←ov]; ring⟩
  have dle := (pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2 a d).mp hp
  rw [degree_eq_natDegree ((Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W)).mpr ha)] at dle
  exact WithBot.coe_le_coe.mp dle

omit [DecidableEq K] in
theorem minus_one_length (h2 : (2:K)≠0) {F : W.FunctionField}
    (ho : HasResidueAtInfinity W h₁ h₂ h₃ F 1) :
    affineLength W (-F-1)⁻¹ = affineLength W F := by
  obtain ⟨z,a,b,hb,hiv,he,ov,res⟩ := ho
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let ψ := (IsLocalRing.residue (Germ W.a₄ W.a₆)).comp ((toGerm W.a₄ W.a₆).comp MvPolynomial.C)
  have two : (2:IsLocalRing.ResidueField (Germ W.a₄ W.a₆)) ≠ 0 := fun e => h2
    (ψ.injective (by simpa only [map_ofNat,map_zero] using e))
  have unit : IsUnit (-z-1) := (IsLocalRing.residue_ne_zero_iff_isUnit (-z-1)).mp (by
    rw [map_sub,map_neg (IsLocalRing.residue (Germ W.a₄ W.a₆)) z,res,map_one]; intro e; exact two (by linear_combination -e))
  let s := -a-b
  let v := unit.unit
  have vs : (v:Germ W.a₄ W.a₆) = -z-1 := unit.unit_spec
  have yep : incl _ _ (v:_) * restrictAffine W h₁ h₂ h₃ b = restrictAffine W h₁ h₂ h₃ s := by
    dsimp only [s]
    rw [vs,map_sub (incl _ _),map_neg (incl W.a₄ W.a₆) z,map_one,sub_mul,neg_mul,one_mul,ov,map_sub,map_neg]
  have bn : φ b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb
  have fr : φ a/φ b=F := (div_eq_iff bn).mpr he
  have sr : φ s/φ b=-F-1 := by dsimp only [s]; rw [map_sub,map_neg,sub_div,neg_div,fr,div_self bn]
  have rs : φ b/φ s=(-F-1)⁻¹ := by rw [←sr,inv_div]
  have hs : s≠0 := by
    intro h
    letI : Nontrivial (Outside W.a₄ W.a₆) := Function.Injective.nontrivial (IsLocalization.injective
      (R:=Germ W.a₄ W.a₆) (M:=Submonoid.powers (param W.a₄ W.a₆)) (Outside W.a₄ W.a₆)
      (Submonoid.powers_le.mpr (parameter_regular W.a₄ W.a₆)))
    have hn := v.isUnit.map (incl W.a₄ W.a₆)
    have hbot := hn.mul hiv
    rw [yep,h,map_zero] at hbot
    exact not_isUnit_zero hbot
  have d₁ := norm_degree_le_of_germ W h₁ h₂ h₃ h2 hb (v:_) yep
  have d₂ := norm_degree_le_of_germ W h₁ h₂ h₃ h2 (a:=b) hs (↑v⁻¹:_) (by
    rw [←yep,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul])
  have denEq : denominatorIdeal W (-F-1)=denominatorIdeal W F := by
    have h := PrescribedDivisors.denominator_rescale W F (-1) (-1) (by exact neg_ne_zero.mpr one_ne_zero)
    rw [map_neg,map_one,neg_one_mul] at h
    convert h using 2
    ring
  have l := length_denominator_add_base W s b hb
  have r := length_denominator_add_base W b s hs
  rw [sr,denEq] at l
  rw [rs,sup_comm (Ideal.span {b})] at r
  dsimp only [affineLength]
  omega

/-- Equality in the origin-enhanced lower bound completely saturates the
positive affine divisor and leaves exactly one extra unit of negative length. -/
theorem exact_sign_saturation (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) (F : W.FunctionField) (vs : CanonicalSigns W h₁ h₂ h₃ G m F)
    (len : affineLength W F=m+1) :
    denominatorIdeal W (F-1)⁻¹ = ∏ i : Fin m, pointIntegralIdeal W (evenPoint G i) ∧
    denominatorIdeal W (-F-1)⁻¹ ≤ ∏ i : Fin m, pointIntegralIdeal W (oddPoint G i) ∧
    affineLength W (-F-1)⁻¹=m+1 := by
  classical
  obtain ⟨ai,bi,an,bn,_,_⟩ := punctured_families G ord hm
  have val (i : Fin m) : HasFiniteValue W F 1 (evenPoint G i) := by
    have v := vs.2 ⟨2*i.val+1,by omega⟩
    change HasFiniteValue W F (if Even (2*i.val+1+1) then 1 else -1) _ at v
    rw [if_pos (show Even (2*i.val+1+1) from ⟨i.val+1,by omega⟩)] at v
    exact v
  have negs (i : Fin m) : HasFiniteValue W (-F) 1 (oddPoint G i) := by
    have v := vs.2 ⟨2*i.val,by omega⟩
    change HasFiniteValue W F (if Even (2*i.val+1) then 1 else -1) _ at v
    rw [if_neg (by rintro ⟨s,e⟩; omega : ¬Even (2*i.val+1))] at v
    cases e : oddPoint G i with
    | zero => exact (bn i e).elim
    | some x y t =>
      change HasFiniteValue W F (-1) (oddPoint G i) at v
      rw [e] at v
      obtain ⟨a,b,hb,field,ev⟩ := v
      exact ⟨-a,b,hb,by rw [map_neg,field,neg_mul],by rw [map_neg,ev,neg_one_mul,neg_neg,one_mul]⟩
  have reject {X : W.FunctionField} {Q : W.Point} (v : HasFiniteValue W X 1 Q) : X≠ -1 := by
    intro e
    rw [e,←map_one (algebraMap K W.FunctionField),←map_neg] at v
    cases h : Q with
    | zero => rw [h] at v; exact v.elim
    | some x y p =>
      rw [h] at v
      have bad := finite_value_unique W v (at_const W p (-1:K))
      exact h2 (by linear_combination bad)
  let i : Fin m := ⟨0,hm⟩
  have hF : F≠1 := by intro e; exact reject (negs i) (congrArg (-·) e)
  have hn : -F≠1 := by intro e; exact reject (val i) (neg_eq_iff_eq_neg.mp e)
  have eP := marked_ideal_le W _ ai an F hF val
  have oP := marked_ideal_le W _ bi bn (-F) hn negs
  refine ⟨?_,oP,(minus_one_length W h₁ h₂ h₃ h2 vs.1).trans len⟩
  let D := denominatorIdeal W (F-1)⁻¹
  let J := ∏ i : Fin m, pointIntegralIdeal W (evenPoint G i)
  let π := (Ideal.Quotient.factorₐ K eP).toLinearMap
  haveI := finite_quotient W (F-1)⁻¹
  have sur : Function.Surjective π := Ideal.Quotient.factor_surjective eP
  haveI := Module.Finite.of_surjective π sur
  have je : Module.finrank K (W.CoordinateRing ⧸ J)=m :=
    (quotientProductEquiv W _ ai an).toLinearEquiv.finrank_eq.trans ((Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin m))
  have le := LinearMap.finrank_le_finrank_of_surjective sur
  have lt := strict_length_one_from_origin W h₁ h₂ h₃ h2 F hF vs.1
  have eq : Module.finrank K (W.CoordinateRing ⧸ D)=Module.finrank K (W.CoordinateRing ⧸ J) := by
    change Module.finrank K (W.CoordinateRing ⧸ J) ≤ affineLength W (F-1)⁻¹ at le
    change affineLength W (F-1)⁻¹ = _; omega
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr sur
  apply le_antisymm eP
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply inj
  change Ideal.Quotient.mk J x = π 0
  rw [map_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact hx

end OrbitSeven.InfinityFibre
