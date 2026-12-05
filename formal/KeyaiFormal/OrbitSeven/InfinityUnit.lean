import KeyaiFormal.OrbitSeven.WeightedPole

/-! The leading coefficient of any nonzero affine function gives a unit in
the local ring at infinity after clearing its exact pole. -/
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open OrbitSeven.InfinityChart
open scoped Polynomial.Bivariate
namespace OrbitSeven
variable {K : Type*} [Field K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

omit [CharZero K] in
theorem infinity_isUnit_iff_parameter_not_dvd (a b : K) (g : Germ a b) :
    IsUnit g ↔ ¬param a b ∣ g := by
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_generated_by_parameter, IsLocalRing.mem_maximalIdeal]
  exact not_not.symm

omit [CharZero K] in
private theorem scaled_unit_succ {f : W.CoordinateRing} {d : ℕ}
    (hb : HasPoleAtMost W h₁ h₂ h₃ f (d+1)) (hn : ¬HasPoleAtMost W h₁ h₂ h₃ f d) :
    ∃ u : (Germ W.a₄ W.a₆)ˣ, incl _ _ (u:_) =
      T W.a₄ W.a₆^(d+1) * restrictAffine W h₁ h₂ h₃ f := by
  let a := W.a₄
  let b := W.a₆
  obtain ⟨g,hg⟩ := hb
  have hu : IsUnit g := by
    apply (infinity_isUnit_iff_parameter_not_dvd _ _ g).mpr
    rintro ⟨v,hv⟩
    apply hn
    refine ⟨v,?_⟩
    change incl a b v = T a b^d * restrictAffine W h₁ h₂ h₃ f
    apply (IsLocalization.Away.algebraMap_isUnit (S:=Outside a b) (param a b)).mul_right_inj.mp
    rw [← map_mul,← hv]
    change incl a b g = _ at hg
    rw [hg,pow_succ]
    ring
  exact ⟨hu.unit,by simpa only [hu.unit_spec] using hg⟩

omit [CharZero K] in
private theorem pole_zero_section {f : W.CoordinateRing} (hf : f≠0)
    (h : (Algebra.norm K[X] f).natDegree=0) :
    ∃ c : K, c≠0 ∧ f = (C c) • (1:W.CoordinateRing) := by
  have n0 := Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W) |>.mpr hf
  have hdeg : (Algebra.norm K[X] f).degree=0 := by rw [degree_eq_natDegree n0,h]; rfl
  obtain ⟨p,q,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
  rw [CoordinateRing.degree_norm_smul_basis] at hdeg
  have le := max_le_iff.mp hdeg.le
  have hq : q=0 := by
    by_contra hq'
    have e := le.2
    rw [degree_eq_natDegree hq',two_nsmul] at e
    exact (show ¬q.natDegree+q.natDegree+3 ≤ 0 by omega) (by exact_mod_cast e)
  rw [hq,zero_smul,add_zero] at hf ⊢
  have hp : p≠0 := fun e => hf (by rw [e,zero_smul])
  have hd : p.natDegree=0 := by
    have e := le.1
    rw [degree_eq_natDegree hp,two_nsmul] at e
    change ((p.natDegree+p.natDegree:ℕ):WithBot ℕ) ≤ 0 at e
    have he : p.natDegree+p.natDegree ≤ 0 := by exact_mod_cast e
    omega
  have hp' := eq_C_of_natDegree_eq_zero hd
  exact ⟨p.coeff 0,fun e => hp (by rw [hp',e,map_zero]),by rw [←hp']⟩

omit [CharZero K] in
/-- Exact pole degree, including order zero, has a unit leading germ. -/
theorem infinity_scaled_unit_of_two_ne_zero (h2 : (2:K)≠0) {f : W.CoordinateRing} (hf : f≠0) :
    ∃ u : (Germ W.a₄ W.a₆)ˣ, incl _ _ (u:_) =
      T W.a₄ W.a₆^(Algebra.norm K[X] f).natDegree * restrictAffine W h₁ h₂ h₃ f := by
  have n0 := Algebra.norm_ne_zero_iff_of_basis (CoordinateRing.basis W) |>.mpr hf
  cases hN : (Algebra.norm K[X] f).natDegree with
  | zero =>
    obtain ⟨c,hc,rfl⟩ := pole_zero_section W hf hN
    let u := (hc.isUnit.map ((toGerm W.a₄ W.a₆).comp MvPolynomial.C)).unit
    refine ⟨u,?_⟩
    rw [pow_zero,one_mul,CoordinateRing.smul,map_mul,map_one,mul_one]
    change coeffMap W.a₄ W.a₆ c = _
    simp only [restrictAffine,CoordinateRing.mk,AdjoinRoot.lift_mk,eval₂_C,coe_eval₂RingHom]
  | succ d =>
    apply scaled_unit_succ W h₁ h₂ h₃
    · rw [pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2,degree_eq_natDegree n0,hN]
    · rw [pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2,degree_eq_natDegree n0,hN]
      exact_mod_cast Nat.not_succ_le_self d

theorem infinity_scaled_unit {f : W.CoordinateRing} (hf : f≠0) :
    ∃ u : (Germ W.a₄ W.a₆)ˣ, incl _ _ (u:_) =
      T W.a₄ W.a₆^(Algebra.norm K[X] f).natDegree * restrictAffine W h₁ h₂ h₃ f :=
  infinity_scaled_unit_of_two_ne_zero W h₁ h₂ h₃ (by norm_num) hf

/-- A quotient with equal numerator and denominator norm degrees extends to
a unit at infinity. The denominator is invertible on the punctured local chart. -/
theorem infinity_ratio_of_equal_degree {f g : W.CoordinateRing} (hf : f≠0) (hg : g≠0)
    (he : (Algebra.norm K[X] f).natDegree=(Algebra.norm K[X] g).natDegree) :
    ∃ u : (Germ W.a₄ W.a₆)ˣ,
      incl _ _ (u:_) * restrictAffine W h₁ h₂ h₃ g = restrictAffine W h₁ h₂ h₃ f ∧
      IsUnit (restrictAffine W h₁ h₂ h₃ g) := by
  obtain ⟨u,hu⟩ := infinity_scaled_unit W h₁ h₂ h₃ hf
  obtain ⟨v,hv⟩ := infinity_scaled_unit W h₁ h₂ h₃ hg
  rw [he] at hu
  let q := (Algebra.norm K[X] g).natDegree
  have hc := IsLocalization.Away.algebraMap_pow_isUnit (S:=Outside W.a₄ W.a₆) (param W.a₄ W.a₆) q
  have hv' := v.isUnit.map (incl W.a₄ W.a₆)
  rw [hv] at hv'
  refine ⟨u/v,hc.mul_right_inj.mp ?_,isUnit_of_mul_isUnit_right hv'⟩
  change T W.a₄ W.a₆^q * (incl _ _ _ * _) = T W.a₄ W.a₆^q * _
  rw [← hu]
  calc
    _ = incl _ _ (↑(u/v) : Germ W.a₄ W.a₆) * (T W.a₄ W.a₆^q * restrictAffine W h₁ h₂ h₃ g) := by ring
    _ = _ := by rw [← hv,← map_mul,← Units.val_mul,div_mul_cancel]

/-- A numerator with smaller or equal norm degree permits a regular ratio at
O; its residue may vanish. The zero numerator is allowed. -/
theorem infinity_ratio_of_le_degree {f g : W.CoordinateRing} (hg : g≠0)
    (he : (Algebra.norm K[X] f).natDegree≤(Algebra.norm K[X] g).natDegree) :
    ∃ u : Germ W.a₄ W.a₆,
      incl _ _ u * restrictAffine W h₁ h₂ h₃ g = restrictAffine W h₁ h₂ h₃ f ∧
      IsUnit (restrictAffine W h₁ h₂ h₃ g) := by
  let q := (Algebra.norm K[X] g).natDegree
  have hf : HasPoleAtMost W h₁ h₂ h₃ f q := by
    rw [pole_iff_norm_degree]
    exact (degree_le_natDegree).trans (WithBot.coe_le_coe.mpr he)
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := infinity_scaled_unit W h₁ h₂ h₃ hg
  have hc := IsLocalization.Away.algebraMap_pow_isUnit (S:=Outside W.a₄ W.a₆) (param W.a₄ W.a₆) q
  have hv' := v.isUnit.map (incl W.a₄ W.a₆)
  rw [hv] at hv'
  refine ⟨u*↑v⁻¹,hc.mul_right_inj.mp ?_,isUnit_of_mul_isUnit_right hv'⟩
  change incl _ _ u = T W.a₄ W.a₆^q * restrictAffine W h₁ h₂ h₃ f at hu
  change T W.a₄ W.a₆^q * (incl _ _ _ * _) = T W.a₄ W.a₆^q * _
  rw [← hu]
  calc
    _ = incl _ _ (u*↑v⁻¹) * (T W.a₄ W.a₆^q * restrictAffine W h₁ h₂ h₃ g) := by ring
    _ = _ := by rw [← hv,← map_mul,mul_assoc,Units.inv_mul,mul_one]

end OrbitSeven
