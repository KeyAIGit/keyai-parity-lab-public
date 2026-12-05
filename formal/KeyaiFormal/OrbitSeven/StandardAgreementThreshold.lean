import KeyaiFormal.OrbitSeven.CanonicalAgreement
import KeyaiFormal.OrbitSeven.StandardOrderConsequences

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.CanonicalAgreement
open FreePole InfinityChart InfinityFibre PuncturedParity RationalCircuit
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Raw bit agreement, counting poles or other incorrect values as misses. -/
def fullBits (G : W.Point) (m : ℕ) (B : W.FunctionField) : ℕ := by
  classical exact (correctSlots W (evenPoint G : Fin m → _) B 0).card +
    (correctSlots W (oddPoint G : Fin m → _) B 1).card +
    if HasResidueAtInfinity W h₁ h₂ h₃ B 0 then 1 else 0

private theorem shift_value {P : W.Point} {B : W.FunctionField} {r : K} (v : HasFiniteValue W B r P) :
    HasFiniteValue W (1-2*B) (1-2*r) P := by
  cases P with
  | zero => exact v.elim
  | some _ _ _ =>
    obtain ⟨a,b,hb,he,ev⟩ := v
    exact ⟨b-(a+a),b,hb,by rw [map_sub,map_add,he]; ring,by rw [map_sub,map_add,ev]; ring⟩

omit [DecidableEq K] in
private theorem shift_origin {B : W.FunctionField} (v : HasResidueAtInfinity W h₁ h₂ h₃ B 0) :
    HasResidueAtInfinity W h₁ h₂ h₃ (1-2*B) 1 := by
  obtain ⟨g,a,b,hb,iu,hf,ov,hz⟩ := v
  exact ⟨1-(g+g),b-(a+a),b,hb,iu,by rw [map_sub,map_add,hf]; ring,
    by rw [map_sub (incl W.a₄ W.a₆),map_one,map_add,sub_mul,one_mul,add_mul,ov,map_sub,map_add],
    by rw [map_sub,map_one,map_add,hz,add_zero,sub_zero]⟩

private theorem bit_count_le_sign_count (G : W.Point) (m : ℕ) (B : W.FunctionField) :
    fullBits W h₁ h₂ h₃ G m B ≤ full W h₁ h₂ h₃ G m (1-2*B) := by
  classical
  have cnt (p : Fin m → W.Point) (r s : K) (rs : 1-2*r=s) :
      (correctSlots W p B r).card≤(correctSlots W p (1-2*B) s).card := by
    apply Finset.card_le_card
    intro i hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,rs ▸ shift_value W (Finset.mem_filter.mp hi).2⟩
  have e := cnt (evenPoint G) 0 1 (by ring)
  have o := cnt (oddPoint G) 1 (-1) (by ring)
  unfold fullBits full punctured
  by_cases z : HasResidueAtInfinity W h₁ h₂ h₃ B 0
  · rw [if_pos z,if_pos (shift_origin W h₁ h₂ h₃ z)]; omega
  · rw [if_neg z]; split <;> omega

omit [DecidableEq K] in
private theorem sign_field (h2 : (2:K) ≠ 0) (B : W.FunctionField) :
    IntermediateField.adjoin K {1-2*B} = IntermediateField.adjoin K {B} := by
  have two : (2:W.FunctionField)≠0 := fun e => h2 ((algebraMap K W.FunctionField).injective (by simpa only [map_ofNat,map_zero] using e))
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    exact sub_mem (one_mem _) (mul_mem (by exact_mod_cast (IntermediateField.adjoin K {B}).natCast_mem 2)
      (IntermediateField.mem_adjoin_simple_self K B))
  · rw [IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    have b : (1-(1-2*B))/2=B := by field_simp; ring
    have mem := div_mem (sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self K (1-2*B)))
      ((IntermediateField.adjoin K {1-2*B}).natCast_mem 2)
    change (1-(1-2*B))/2 ∈ IntermediateField.adjoin K {1-2*B} at mem
    rw [b] at mem
    exact mem

/-- Matching a raw canonical bit in field arithmetic obeys the same depth
bound as matching a raw sign. Rescaling preserves the generated field, so
the bound uses the depth of B itself. -/
theorem full_bits_le_of_depth [W.IsElliptic] (h2 : (2:K)≠0)
    (G : W.Point) {m : ℕ} (hm : 0<m) (order : addOrderOf G=2*m+1)
    (B : W.FunctionField) (bz : B≠0) (bo : B≠1) {t : ℕ} (expr : AtDepth W t B) :
    fullBits W h₁ h₂ h₃ G m B ≤ 6*2^t := by
  classical
  have two : (2:W.FunctionField)≠0 := fun e => h2 ((algebraMap K W.FunctionField).injective (by simpa only [map_ofNat,map_zero] using e))
  have np : 1-2*B ≠ 1 := by intro e; exact bz ((mul_eq_zero.mp (by linear_combination -e : 2*B=0)).resolve_left two)
  have nn : 1-2*B ≠ -1 := by
    intro e
    have h : 2*(B-1)=0 := by linear_combination -e
    exact bo (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two))
  by_cases ht : Transcendental K B
  · obtain ⟨a,b,bn,repr,au,bu⟩ := presentation_of_depth W h₁ h₂ h₃ h2 expr
    have dim := PoleGrowth.rank_ratio_le_of_two_ne_zero W h₁ h₂ h₃ h2 bn (3*2^t) au bu (repr.symm ▸ ht)
    rw [repr,←sign_field W h2 B] at dim
    have b := (bit_count_le_sign_count W h₁ h₂ h₃ G m B).trans
      (full_le_twice_degree W h₁ h₂ h₃ h2 G hm order _ np nn dim)
    omega
  · have nil {r : K} (p : Fin m → W.Point) (ne : B≠algebraMap K _ r) : correctSlots W p B r=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i h
      exact ht (FreeFibreLower.transcendental_of_value W B r (p i) (Finset.mem_filter.mp h).2 ne)
    unfold fullBits
    rw [nil (r:=0) _ (by simpa using bz),nil (r:=1) _ (by simpa using bo),Finset.card_empty,zero_add,zero_add]
    have pos : 0<(2:ℕ)^t := pow_pos (by decide) _
    split <;> omega

end OrbitSeven.CanonicalAgreement

namespace OrbitSeven.StandardOrder
open CanonicalAgreement RationalCircuit
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

theorem beat_majority_arithmetic {t : ℕ} (h : m+1<6*2^t) : 253≤t := by
  by_contra! small
  have p : (2:ℕ)^t ≤ 2^252 := Nat.pow_le_pow_right (by decide) (by omega)
  have gap : 6*2^252 ≤ m+1 := by decide
  omega

/-- Raw canonical bit agreement beyond the full-subgroup majority baseline
at the standard order forces coordinate-expression depth at least 253. -/
theorem raw_bit_majority_depth (h2 : (2:K)≠0) (G : W.Point) (ord : addOrderOf G=n)
    (B : W.FunctionField) {t : ℕ} (expr : AtDepth W t B)
    (improvement : m+1 < fullBits W h₁ h₂ h₃ G m B) : 253≤t := by
  have base (c:K) := full_constant W h₁ h₂ h₃ G parameters.1 (ord.trans parameters.2.1) c
  have zero : B≠0 := by
    intro h
    have le := bit_count_le_sign_count W h₁ h₂ h₃ G m B
    rw [h,mul_zero,sub_zero] at le
    have eq := base 1
    have sep : (1:K)≠ -1 := fun e => h2 (by linear_combination e)
    have val : full W h₁ h₂ h₃ G m 1=m+1 := by simpa [sep] using eq
    rw [val] at le
    rw [h] at improvement
    omega
  have one : B≠1 := by
    intro h
    have le := bit_count_le_sign_count W h₁ h₂ h₃ G m B
    rw [h,mul_one,show (1:W.FunctionField)-2= -1 by ring] at le
    have eq := base (-1)
    have sep : (-1:K)≠ 1 := fun e => h2 (by linear_combination -e)
    have val : full W h₁ h₂ h₃ G m (-1)=m := by simpa [sep] using eq
    rw [val] at le
    rw [h] at improvement
    omega
  exact beat_majority_arithmetic (improvement.trans_le (full_bits_le_of_depth W h₁ h₂ h₃ h2 G
    parameters.1 (ord.trans parameters.2.1) B zero one expr))

end OrbitSeven.StandardOrder
