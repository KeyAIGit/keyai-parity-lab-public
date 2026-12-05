import KeyaiFormal.OrbitSeven.MobiusLength
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
variable {K : Type*} [Field K] [CharZero K] (W : Affine K)

/-- Polar length on the affine chart over the ground field. -/
noncomputable abbrev affineLength (F : W.FunctionField) : ℕ :=
  Module.finrank K (W.CoordinateRing ⧸ denominatorIdeal W F)

private theorem norm_sum_diff_max (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (v u : W.CoordinateRing) (N : ℕ)
    (e : N=max (Algebra.norm K[X] v).natDegree (Algebra.norm K[X] u).natDegree) (pos : 0<N) :
    (Algebra.norm K[X] (v+u)).natDegree ≤ N ∧ (Algebra.norm K[X] (v-u)).natDegree ≤ N ∧
    ((Algebra.norm K[X] (v+u)).natDegree=N ∨ (Algebra.norm K[X] (v-u)).natDegree=N) := by
  have vL : (Algebra.norm K[X] v).natDegree≤N := by omega
  have uL : (Algebra.norm K[X] u).natDegree≤N := by omega
  have p := natDegree_add_le W h₁ h₂ h₃ v u N vL uL
  have m : (Algebra.norm K[X] (v-u)).natDegree≤N := by
    rw [sub_eq_add_neg]
    exact natDegree_add_le W h₁ h₂ h₃ v (-u) N vL ((norm_degree_neg W u).trans_le uL)
  refine ⟨p,m,?_⟩
  by_contra! he
  have pm : (Algebra.norm K[X] (v+u)).natDegree≤N-1 := by omega
  have mm : (Algebra.norm K[X] (v-u)).natDegree≤N-1 := by omega
  have h := natDegree_add_le W h₁ h₂ h₃ (v+u) (v-u) (N-1) pm mm
  rw [show v+u+(v-u)=v+v by abel,norm_degree_double] at h
  have j := natDegree_add_le W h₁ h₂ h₃ (v+u) (-(v-u)) (N-1) pm ((norm_degree_neg W _).trans_le mm)
  rw [show v+u+-(v-u)=u+u by abel,norm_degree_double] at j
  omega

/-- One of the two reciprocal signed Möbius transforms of F is regular at O
with affine pole degree the larger of the affine zero and pole degrees of F.
The original function may have a pole or a zero at O. -/
theorem regular_mobius_max (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (F : W.FunctionField) (hn : F≠0) (hpos : 0<max (affineLength W F) (affineLength W F⁻¹)) :
    let M := max (affineLength W F) (affineLength W F⁻¹)
    let Y := (1-F)/(1+F)
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y M ∨
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃ Y⁻¹ M := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective W.CoordinateRing F
  replace hv : v≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have vn : φ v ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hv
  have un : u≠0 := by rintro rfl; rw [map_zero,zero_div] at he; exact hn he.symm
  let base := Ideal.span {v} ⊔ (Ideal.span {u} : Ideal W.CoordinateRing)
  let M := max (affineLength W F) (affineLength W F⁻¹)
  let N := max (Algebra.norm K[X] v).natDegree (Algebra.norm K[X] u).natDegree
  have bl := length_denominator_add_base W u v hv
  rw [he,sup_comm (Ideal.span {u})] at bl
  have bu := length_denominator_add_base W v u un
  have hi : φ v/φ u=F⁻¹ := by rw [←he,inv_div]
  rw [hi] at bu
  change affineLength W F + Module.finrank K (W.CoordinateRing ⧸ base)=_ at bl
  change affineLength W F⁻¹ + Module.finrank K (W.CoordinateRing ⧸ base)=_ at bu
  have mb : M + Module.finrank K (W.CoordinateRing ⧸ base) = N := by dsimp [M,N]; omega
  have pn : 0<N := by change 0<M at hpos; omega
  have hh := norm_sum_diff_max W h₁ h₂ h₃ v u N rfl pn
  have eh : (1-F)/(1+F) = φ (v-u)/φ (v+u) := by
    change φ u/φ v=F at he
    rw [←he,←div_self vn,←sub_div,←add_div,div_div_div_cancel_right₀ vn,map_sub,map_add]
  have reg (a b : W.CoordinateRing) (eb : Ideal.span {a} ⊔ Ideal.span {b}=base)
      (db : (Algebra.norm K[X] b).natDegree=N) (da : (Algebra.norm K[X] a).natDegree≤N) :
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ (φ a/φ b) M := by
    have bn : b≠0 := by
      rintro rfl
      have hz := (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr (rfl : (0:W.CoordinateRing)=0)
      rw [hz,Polynomial.natDegree_zero] at db
      omega
    have l := length_denominator_add_base W a b bn
    rw [eb,db] at l
    obtain ⟨g,eg,unit⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ bn (db.symm ▸ da)
    refine ⟨by dsimp only [φ]; omega,g,a,b,bn,unit,?_,eg⟩
    exact (div_mul_cancel₀ _ (show φ b≠0 by simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne bn)).symm
  dsimp only
  rw [eh,inv_div]
  rcases hh.2.2 with h|h
  · exact Or.inl (reg _ _ (span_sum_diff W v u) h hh.2.1)
  · exact Or.inr (reg _ _ ((sup_comm ..).trans (span_sum_diff W v u)) h hh.1)
end OrbitSeven
