import KeyaiFormal.OrbitSeven.DenominatorLength
import KeyaiFormal.OrbitSeven.CosetMobius
import KeyaiFormal.OrbitSeven.BalancedFibres

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole

variable {K : Type*} [Field K] [CharZero K] (W : Affine K)

private theorem span_sum_diff (f g : W.CoordinateRing) :
    Ideal.span {f-g} ⊔ Ideal.span {f+g} = Ideal.span {f} ⊔ Ideal.span {g} := by
  let A := Ideal.span {f} ⊔ (Ideal.span {g} : Ideal W.CoordinateRing)
  let B := Ideal.span {f-g} ⊔ (Ideal.span {f+g} : Ideal W.CoordinateRing)
  have hm (a b : W.CoordinateRing) : a ∈ Ideal.span {a} ⊔ (Ideal.span {b} : Ideal W.CoordinateRing) ∧
      b ∈ Ideal.span {a} ⊔ (Ideal.span {b} : Ideal W.CoordinateRing) :=
    ⟨(show Ideal.span {a} ≤ _ from le_sup_left) (Ideal.mem_span_singleton_self a),
     (show Ideal.span {b} ≤ _ from le_sup_right) (Ideal.mem_span_singleton_self b)⟩
  have h := hm f g
  have k := hm (f-g) (f+g)
  have hu : IsUnit (2:W.CoordinateRing) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)).map (algebraMap K W.CoordinateRing)
  apply le_antisymm
  · exact sup_le ((Ideal.span_singleton_le_iff_mem A).mpr (A.sub_mem h.1 h.2))
      ((Ideal.span_singleton_le_iff_mem A).mpr (A.add_mem h.1 h.2))
  · apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem B).mpr
      apply (B.unit_mul_mem_iff_mem hu).mp
      simpa only [show 2*f=(f-g)+(f+g) by ring] using B.add_mem k.1 k.2
    · apply (Ideal.span_singleton_le_iff_mem B).mpr
      apply (B.unit_mul_mem_iff_mem hu).mp
      simpa only [show 2*g=(f+g)-(f-g) by ring] using B.sub_mem k.2 k.1

/-- With comparable affine presentations of equal norm degree, the marked
Möbius transform or its reciprocal extends across O with the same affine pole
length as the original function. Common affine base points are permitted. -/
theorem regular_mobius_choice (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (F : W.FunctionField) (m : ℕ) (hm : 0<m)
    (len : Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F)=m)
    (u v : W.CoordinateRing) (hv : v≠0)
    (he : algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v = F)
    (de : (Algebra.norm K[X] u).natDegree=(Algebra.norm K[X] v).natDegree) :
    let Y := (1-F)/(1+F)
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y m ∨
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y⁻¹ m := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have vn : φ v ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hv
  let base := Ideal.span {v} ⊔ (Ideal.span {u} : Ideal W.CoordinateRing)
  have bl := length_denominator_add_base W u v hv
  rw [he,len,sup_comm (Ideal.span {u})] at bl
  change m+Module.finrank K (W.CoordinateRing ⧸ base) = _ at bl
  have pos : 0 < (Algebra.norm K[X] v).natDegree := by omega
  have hh := norm_degree_sum_or_sub W h₁ h₂ h₃ v u pos rfl de
  have eh : (1-F)/(1+F) = φ (v-u)/φ (v+u) := by
    change φ u/φ v=F at he
    rw [←he,←div_self vn,←sub_div,←add_div,div_div_div_cancel_right₀ vn,map_sub,map_add]
  have regular (a b : W.CoordinateRing)
      (eb : Ideal.span {a} ⊔ Ideal.span {b}=base)
      (bd : (Algebra.norm K[X] b).natDegree=(Algebra.norm K[X] v).natDegree)
      (ad : (Algebra.norm K[X] a).natDegree≤(Algebra.norm K[X] v).natDegree) :
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ (φ a/φ b) m := by
    have bn : b≠0 := by
      rintro rfl
      have hn := (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr (rfl : (0:W.CoordinateRing)=0)
      rw [hn,Polynomial.natDegree_zero] at bd
      omega
    have l := length_denominator_add_base W a b bn
    rw [eb,bd] at l
    obtain ⟨g,eg,unit⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ bn (bd.symm ▸ ad)
    refine ⟨by dsimp only [φ]; omega,g,a,b,bn,unit,?_,eg⟩
    exact (div_mul_cancel₀ _ (show φ b≠0 by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne bn)).symm
  dsimp only
  rw [eh,inv_div]
  rcases hh.2.2 with h|h
  · exact Or.inl (regular _ _ (span_sum_diff W v u) h hh.2.1)
  · exact Or.inr (regular _ _ ((sup_comm ..).trans (span_sum_diff W v u)) h hh.1)

variable [DecidableEq K]

omit [CharZero K] in
theorem finite_value_inv {F : W.FunctionField} {r : K} {P : W.Point} (hr : r≠0)
    (hv : HasFiniteValue W F r P) : HasFiniteValue W F⁻¹ r⁻¹ P := by
  cases P with
  | zero => exact hv.elim
  | some x y p =>
    obtain ⟨a,b,hb,he,ev⟩ := hv
    have non : evalPoint W p.1 a ≠ 0 := ev ▸ mul_ne_zero hr hb
    have fa : a≠0 := by rintro rfl; exact non (map_zero _)
    have hF : F≠0 := by
      rintro rfl
      rw [zero_mul] at he
      exact fa (IsFractionRing.injective W.CoordinateRing W.FunctionField (he.trans (map_zero _).symm))
    refine ⟨b,a,non,?_,?_⟩
    · rw [he,inv_mul_cancel_left₀ hF]
    · rw [ev,inv_mul_cancel_left₀ hr]

theorem prescribes_inv {ι : Type*} {a b : ι → W.Point} {F : W.FunctionField}
    (h : BalancedFibres.Prescribes W a b F) : BalancedFibres.Prescribes W a b F⁻¹ :=
  ⟨fun i => by simpa only [inv_one] using finite_value_inv W one_ne_zero (h.1 i),
   fun i => by simpa only [inv_neg,inv_one] using finite_value_inv W (neg_ne_zero.mpr one_ne_zero) (h.2 i)⟩

end OrbitSeven
