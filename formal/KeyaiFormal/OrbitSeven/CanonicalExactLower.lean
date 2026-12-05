import KeyaiFormal.OrbitSeven.MobiusResidue

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.InfinityFibre
open InfinityChart FreePole

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

private theorem strict_degree_at_zero (h2 : (2:K)≠0) {a b : W.CoordinateRing}
    (ha : a≠0) (hb : b≠0) (g : Germ W.a₄ W.a₆) (hz : IsLocalRing.residue _ g=0)
    (overlap : incl _ _ g * restrictAffine W h₁ h₂ h₃ b = restrictAffine W h₁ h₂ h₃ a) :
    (Algebra.norm K[X] a).natDegree < (Algebra.norm K[X] b).natDegree := by
  let A := (Algebra.norm K[X] a).natDegree
  let B := (Algebra.norm K[X] b).natDegree
  let t := param W.a₄ W.a₆
  let ι := incl W.a₄ W.a₆
  let ρ := restrictAffine W h₁ h₂ h₃
  obtain ⟨ua,ea⟩ := infinity_scaled_unit_of_two_ne_zero W h₁ h₂ h₃ h2 ha
  obtain ⟨ub,eb⟩ := infinity_scaled_unit_of_two_ne_zero W h₁ h₂ h₃ h2 hb
  change ι (ua:_) = ι t^A * ρ a at ea
  change ι (ub:_) = ι t^B * ρ b at eb
  change ι g * ρ b=ρ a at overlap
  have inj : Function.Injective ι := IsLocalization.injective (R:=Germ W.a₄ W.a₆) (M:=Submonoid.powers t) (Outside W.a₄ W.a₆) (Submonoid.powers_le.mpr
    (parameter_regular W.a₄ W.a₆) : Submonoid.powers t ≤ nonZeroDivisors (Germ W.a₄ W.a₆))
  by_contra! nlt
  obtain ⟨d,ad⟩ := Nat.exists_eq_add_of_le nlt
  have elem : (ua:Germ W.a₄ W.a₆) = g*t^d*(ub:Germ W.a₄ W.a₆) := inj (by
    rw [ea,←overlap,show A=B+d from ad,pow_add,map_mul,map_mul,map_pow,eb]
    ring)
  have hr := congrArg (IsLocalRing.residue _) elem
  rw [map_mul,map_mul,hz,zero_mul,zero_mul] at hr
  exact (ua.isUnit.map (IsLocalRing.residue _)).ne_zero hr

theorem strict_length_one_from_origin (h2 : (2:K)≠0)
    (F : W.FunctionField) (hf : F≠1)
    (ho : HasResidueAtInfinity W h₁ h₂ h₃ F 1)
    : affineLength W (F-1)⁻¹ < affineLength W F := by
  classical
  obtain ⟨g,a,b,hb,_,he,ov,hg⟩ := ho
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let s := a-b
  have bn : φ b≠0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb
  have fr : φ a/φ b=F := (div_eq_iff bn).mpr he
  have sr : φ s/φ b=F-1 := by dsimp [s]; rw [map_sub,sub_div,fr,div_self bn]
  have rs : φ b/φ s=(F-1)⁻¹ := by rw [←sr,inv_div]
  have hs : s≠0 := by intro eq; rw [eq,map_zero,zero_div] at sr; exact hf (sub_eq_zero.mp sr.symm)
  have ed := length_denominator_add_base W s b hb
  have ei := length_denominator_add_base W b s hs
  rw [sr,subtract_one_denominator] at ed
  rw [rs,sup_comm (Ideal.span {b})] at ei
  have lt := strict_degree_at_zero W h₁ h₂ h₃ h2 hs hb (g-1) (by rw [map_sub,hg,map_one,sub_self])
    (by dsimp [s]; rw [map_sub (incl _ _),map_one,sub_mul,one_mul,ov,map_sub])
  dsimp only [affineLength]
  omega

theorem marked_ideal_le [DecidableEq K] {ι : Type*} [Fintype ι] (p : ι → W.Point)
    (hi : Function.Injective p) (hn : ∀ i,p i≠0) (F : W.FunctionField) (hf : F≠1)
    (hv : ∀ i,HasFiniteValue W F 1 (p i)) :
    denominatorIdeal W (F-1)⁻¹ ≤ ∏ i,pointIntegralIdeal W (p i) := by
  classical
  let D := denominatorIdeal W (F-1)⁻¹
  let J := ∏ i,pointIntegralIdeal W (p i)
  have hle : D ≤ J := by
    have pp : Pairwise (Function.onFun IsCoprime (fun i => pointIntegralIdeal W (p i))) := by
      intro i j n
      haveI := point_maximal W _ (hn i)
      haveI := point_maximal W _ (hn j)
      exact Ideal.isCoprime_of_isMaximal (fun eq => n (hi (integrals_inj W eq)))
    dsimp only [J]
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ h => pp h)]
    refine le_iInf fun i => le_iInf fun _ => ?_
    cases eq : p i with
    | zero => exact (hn i eq).elim
    | some x y q => exact inverse_denominator_at_value W hf q (eq ▸ hv i)
  exact hle

theorem finite_quotient (F : W.FunctionField) : Module.Finite K (W.CoordinateRing ⧸ denominatorIdeal W F) := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  exact he ▸ finite_denominator_quot W a b (mem_nonZeroDivisors_iff_ne_zero.mp hb)

/-- An actual origin mark of value one contributes one in addition to the
distinct affine one-fibre points in every characteristic other than two. -/
theorem one_fibre_plus_origin_le [DecidableEq K] (h2 : (2:K)≠0)
    {ι : Type*} [Fintype ι] (p : ι → W.Point) (hi : Function.Injective p)
    (hn : ∀ i,p i≠0) (F : W.FunctionField) (hf : F≠1)
    (ho : HasResidueAtInfinity W h₁ h₂ h₃ F 1)
    (hv : ∀ i,HasFiniteValue W F 1 (p i)) :
    Fintype.card ι + 1 ≤ affineLength W F := by
  classical
  have lt := strict_length_one_from_origin W h₁ h₂ h₃ h2 F hf ho
  let D := denominatorIdeal W (F-1)⁻¹
  let J := ∏ i,pointIntegralIdeal W (p i)
  have hle := marked_ideal_le W p hi hn F hf hv
  haveI := finite_quotient W (F-1)⁻¹
  have le := LinearMap.finrank_le_finrank_of_surjective (f:=(Ideal.Quotient.factorₐ K hle).toLinearMap)
    (Ideal.Quotient.factor_surjective hle)
  have eq : Module.finrank K (W.CoordinateRing ⧸ J)=Fintype.card ι :=
    (quotientProductEquiv W p hi hn).toLinearEquiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card K)
  dsimp only [affineLength]
  change Module.finrank K (W.CoordinateRing ⧸ J) ≤ affineLength W (F-1)⁻¹ at le
  dsimp only [affineLength] at lt le
  omega

/-- Exact sign labels on the entire cyclic subgroup: infinity has its actual
local-ring residue, and the other canonical representatives lie in [1,2m]. -/
def CanonicalSigns [DecidableEq K] (G : W.Point) (m : ℕ) (F : W.FunctionField) : Prop :=
  HasResidueAtInfinity W h₁ h₂ h₃ F 1 ∧
    ∀ j : Fin (2*m), HasFiniteValue W F (if Even (j.val+1) then 1 else -1) ((j.val+1) • G)

/-- The full canonical exact signs force at least m+1 poles, with affine
length equal to the whole polar length because the actual infinity germ is regular. -/
theorem canonical_exact_lower [DecidableEq K] (h2 : (2:K)≠0)
    (G : W.Point) (m : ℕ) (hm : 0<m) (order : addOrderOf G=2*m+1)
    (F : W.FunctionField) (h : CanonicalSigns W h₁ h₂ h₃ G m F) :
    m+1 ≤ affineLength W F := by
  let p := fun i : Fin m => (2*(i.val+1)) • G
  have inj : Function.Injective p := by
    intro i j eq
    have ei : 2*(i.val+1)<2*m+1 := by omega
    have ej : 2*(j.val+1)<2*m+1 := by omega
    change (2*(i.val+1)) • G = (2*(j.val+1)) • G at eq
    rw [nsmul_inj_mod,order,Nat.mod_eq_of_lt ei,Nat.mod_eq_of_lt ej] at eq
    apply Fin.ext
    omega
  have pn : ∀ i,p i≠0 := by
    intro i eq
    have e : 2*m+1∣2*(i.val+1) := order ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr eq
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) e
  have fn : F≠1 := by
    intro eq
    have v := h.2 (⟨0,by omega⟩:Fin (2*m))
    change HasFiniteValue W F (if Even (1:ℕ) then 1 else -1) (1 • G) at v
    rw [if_neg (by decide : ¬Even (1:ℕ)),one_nsmul] at v
    rw [eq,←map_one (algebraMap K W.FunctionField)] at v
    cases e : G with
    | zero => rw [e] at v; exact v.elim
    | some x y t =>
      rw [e] at v
      have e := finite_value_unique W v (at_const W t (1:K))
      exact h2 (by linear_combination -e)
  have vals (i : Fin m) : HasFiniteValue W F 1 (p i) := by
    let j : Fin (2*m) := ⟨2*i.val+1,by omega⟩
    have v := h.2 j
    have e : j.val+1=2*(i.val+1) := by dsimp [j]; omega
    rw [e,if_pos (even_two_mul _)] at v
    exact v
  simpa only [Fintype.card_fin] using one_fibre_plus_origin_le W h₁ h₂ h₃ h2 p inj pn F fn h.1 vals
end OrbitSeven.InfinityFibre
