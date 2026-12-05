import KeyaiFormal.OrbitSeven.CanonicalEvenLower
import KeyaiFormal.OrbitSeven.CanonicalCircuitLower

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.InfinityFibre

open FreePole InfinityChart RationalCircuit

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- The bit convention uses the local residue zero at O and the natural
canonical index modulo two as an element of the ground field elsewhere. -/
def BitValues (G : W.Point) (m : ℕ) (B : W.FunctionField) : Prop :=
  HasResidueAtInfinity W h₁ h₂ h₃ B 0 ∧ ∀ j : Fin (2*m),
    HasFiniteValue W B (((j.val+1)%2 : ℕ) : K) ((j.val+1) • G)

/-- An exact bit-valued rational function gives exact signs on the same marked
subgroup under the affine change of target B ↦ 1−2B, including at O. -/
theorem signs_of_bits {G : W.Point} {m : ℕ} {B : W.FunctionField}
    (h : BitValues W h₁ h₂ h₃ G m B) : CanonicalSigns W h₁ h₂ h₃ G m (1-2*B) := by
  constructor
  · obtain ⟨g,a,b,hb,iu,hf,ov,hz⟩ := h.1
    refine ⟨1-(g+g),b-(a+a),b,hb,iu,?_,?_,?_⟩
    · rw [map_sub,map_add,hf]
      ring
    · rw [map_sub (incl W.a₄ W.a₆),map_one,map_add,sub_mul,one_mul,add_mul,ov,map_sub,map_add]
    · rw [map_sub,map_one,map_add,hz,add_zero,sub_zero]
  · intro j
    let k := j.val+1
    let Q := k • G
    have v : HasFiniteValue W B ((k%2:ℕ):K) Q := h.2 j
    have val : HasFiniteValue W (1-2*B) (1-2*((k%2:ℕ):K)) Q := by
      cases e : Q with
      | zero => rw [e] at v; exact v.elim
      | some x y p =>
        rw [e] at v
        obtain ⟨a,b,hb,he,ev⟩ := v
        refine ⟨b-(a+a),b,hb,?_,?_⟩
        · rw [map_sub,map_add,he]; ring
        · rw [map_sub,map_add,ev]; ring
    change HasFiniteValue W (1-2*B) (if Even k then 1 else -1) Q
    by_cases even : Even k
    · have zero := Nat.even_iff.mp even
      simpa only [if_pos even,zero,Nat.cast_zero,mul_zero,sub_zero] using val
    · have odd : k%2=1 := by have := Nat.mod_lt k (by decide : 0<2); have := mt Nat.even_iff.mpr even; omega
      rw [if_neg even]
      simpa only [odd,Nat.cast_one,mul_one,show (1:K)-2= -1 by ring] using val

omit [DecidableEq K] in
theorem bit_denominator_preserved (h2 : (2:K)≠0) (B : W.FunctionField) :
    denominatorIdeal W (1-2*B)=denominatorIdeal W B := by
  have h := PrescribedDivisors.denominator_rescale W B 1 (-2) (neg_ne_zero.mpr h2)
  simpa only [map_one,map_neg,map_ofNat,neg_mul,sub_eq_add_neg] using h

theorem bit_polar_lower [W.IsElliptic] (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) (B : W.FunctionField) (h : BitValues W h₁ h₂ h₃ G m B) :
    (if m%2=0 then m+2 else m+1) ≤ affineLength W B := by
  have hsign := signs_of_bits W h₁ h₂ h₃ h
  by_cases he : m%2=0
  · rw [if_pos he]
    have low := canonical_even_polar_lower W h₁ h₂ h₃ h2 G m hm ord he _ hsign
    dsimp only [affineLength] at low ⊢
    rwa [bit_denominator_preserved W h2 B] at low
  · rw [if_neg he]
    have low := canonical_exact_lower W h₁ h₂ h₃ h2 G m hm ord _ hsign
    dsimp only [affineLength] at low ⊢
    rwa [bit_denominator_preserved W h2 B] at low

/-- The same lower bound applies directly to the extension degree of B. -/
theorem bit_rank_lower [W.IsElliptic] (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) (B : W.FunctionField) (h : BitValues W h₁ h₂ h₃ G m B) :
    ((if m%2=0 then m+2 else m+1 : ℕ):Cardinal) ≤ Module.rank (IntermediateField.adjoin K {B}) W.FunctionField := by
  letI := QuadraticNormality.smooth_affine_normal_of_two_ne_zero W h2 h₁ h₂ h₃
  exact (Nat.cast_le.mpr (bit_polar_lower W h₁ h₂ h₃ h2 G m hm ord B h)).trans
    (PrescribedDivisors.affine_length_le_rank_of_normal W B)

/-- Directly bounds the original bit expression's depth without appending
any sign conversion gates to it. -/
theorem bit_depth_lower [W.IsElliptic] (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) {B : W.FunctionField} {t : ℕ} (circuit : AtDepth W t B)
    (h : BitValues W h₁ h₂ h₃ G m B) : (if m%2=0 then m+2 else m+1) ≤ 3*2^t := by
  obtain ⟨a,b,bn,repr,_,bd⟩ := presentation_of_depth W h₁ h₂ h₃ h2 circuit
  have l := length_denominator_add_base W a b bn
  rw [repr] at l
  have low := bit_polar_lower W h₁ h₂ h₃ h2 G m hm ord B h
  dsimp only [affineLength] at low
  dsimp only [normDegree] at bd
  omega

end OrbitSeven.InfinityFibre
