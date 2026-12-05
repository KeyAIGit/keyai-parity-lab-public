import KeyaiFormal.OrbitSeven.PrimeCosetMinimum

/-! Transport of the marked input sets, the sign partition, and the generated
function field under changes of multiplicative coset data. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
variable {q : ℕ} [Fact q.Prime]
variable {A : Type*} [AddCommGroup A]

/-- Changing a representative by an element of H permutes its point list. -/
theorem cosetPoint_change_rep (H : Subgroup (ZMod q)ˣ) (c d : (ZMod q)ˣ)
    (hd : c⁻¹*d ∈ H) (P : A) :
    Set.range (cosetPoint H c P) = Set.range (cosetPoint H d P) := by
  let r : H := ⟨c⁻¹*d,hd⟩
  have he : d = c * (r : (ZMod q)ˣ) := by simp [r]
  have eq (u : H) : cosetPoint H d P u = cosetPoint H c P (r*u) := by
    simp only [cosetPoint,he,Units.val_mul,Subgroup.coe_mul,cosetPoint,mul_assoc]
  ext Q
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨r⁻¹*u,by rw [eq,mul_inv_cancel_left]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨r*u,(eq u).symm⟩

/-- Rescaling the marked generator by m matches the old point list indexed
by the translated coset mcH. -/
theorem cosetPoint_change_generator (H : Subgroup (ZMod q)ˣ) (c m : (ZMod q)ˣ)
    (P : A) (hp : addOrderOf P=q) (u : H) :
    cosetPoint H c ((m : ZMod q).val • P) u = cosetPoint H (m*c) P u := by
  change _ • (_ • P) = _ • P
  rw [smul_smul,nsmul_inj_mod,hp]
  simp only [Units.val_mul,← ZMod.val_mul,Nat.mod_eq_of_lt (ZMod.val_lt _)]
  congr 1
  ring

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
open FreePole

theorem separatesCosets_change_rep (H : Subgroup (ZMod q)ˣ) (c c' e e' : (ZMod q)ˣ)
    (hc : c⁻¹*c' ∈ H) (he : e⁻¹*e' ∈ H) (P : W.Point) (F : W.FunctionField) :
    separatesCosets W H c e P F ↔ separatesCosets W H c' e' P F := by
  unfold separatesCosets
  rw [cosetPoint_change_rep H c c' hc,cosetPoint_change_rep H e e' he]

theorem separatesCosets_change_generator (H : Subgroup (ZMod q)ˣ) (c e m : (ZMod q)ˣ)
    (P : W.Point) (hp : addOrderOf P=q) (F : W.FunctionField) :
    separatesCosets W H c e ((m : ZMod q).val • P) F ↔
      separatesCosets W H (m*c) (m*e) P F := by
  unfold separatesCosets
  rw [show cosetPoint H c ((m:ZMod q).val • P) = cosetPoint H (m*c) P from
    funext (cosetPoint_change_generator H c m P hp),
    show cosetPoint H e ((m:ZMod q).val • P) = cosetPoint H (m*e) P from
    funext (cosetPoint_change_generator H e m P hp)]

private theorem finite_neg {F : W.FunctionField} {k : K} {P : W.Point}
    (h : HasFiniteValue W F k P) : HasFiniteValue W (-F) (-k) P := by
  cases P with
  | zero => exact h.elim
  | some x y p =>
    obtain ⟨a,b,hb,he,hv⟩ := h
    exact ⟨-a,b,hb,by rw [map_neg,he,neg_mul],by rw [map_neg,hv,neg_mul]⟩

/-- Swapping the two marked cosets replaces the separator by its negative.
The rational function generates precisely the same intermediate field. -/
theorem separatesCosets_swap (H : Subgroup (ZMod q)ˣ) (c e : (ZMod q)ˣ) (P : W.Point)
    (F : W.FunctionField) :
    (separatesCosets W H c e P F ↔ separatesCosets W H e c P (-F)) ∧
      IntermediateField.adjoin K {-F} = IntermediateField.adjoin K {F} := by
  constructor
  · constructor
    · rintro ⟨ha,hb⟩
      exact ⟨fun Q hQ => by simpa using finite_neg W (hb Q hQ), fun Q hQ => finite_neg W (ha Q hQ)⟩
    · rintro ⟨ha,hb⟩
      exact ⟨fun Q hQ => by simpa using finite_neg W (hb Q hQ),
        fun Q hQ => by simpa using finite_neg W (ha Q hQ)⟩
  · apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
    · exact Set.singleton_subset_iff.mpr ((IntermediateField.adjoin K {F}).neg_mem
        (IntermediateField.mem_adjoin_simple_self K F))
    · apply Set.singleton_subset_iff.mpr
      change F ∈ IntermediateField.adjoin K {-F}
      have h := (IntermediateField.adjoin K {-F}).neg_mem (IntermediateField.mem_adjoin_simple_self K (-F))
      simpa only [neg_neg] using h

end OrbitSeven
