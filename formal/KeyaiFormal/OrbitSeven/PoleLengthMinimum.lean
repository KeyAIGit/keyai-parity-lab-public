import KeyaiFormal.OrbitSeven.PrimeCosetMinimum
import KeyaiFormal.OrbitSeven.DenominatorLength

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- The prime index-two interpolation theorem in terms of the length of the
    actual affine pole scheme; all functions admitted here are regular at O. -/
theorem prime_coset_pole_length {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (H : Subgroup (ZMod q)ˣ) (hi : H.index=2) (c e : (ZMod q)ˣ)
    (hd : c⁻¹*e ∉ H) (P : W.Point) (hp : addOrderOf P=q) (d : ℕ) :
    (∃ (F : W.FunctionField) (k : ℕ), separatesCosets W H c e P F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔ (q-1)/2 ≤ d := by
  classical
  letI := Fintype.ofFinite H
  constructor
  · rintro ⟨F,k,hf,hreg,hd'⟩
    have hn : F ≠ 1 := by
      intro h
      let Q := cosetPoint H e P 1
      have hv := hf.2 Q ⟨1,rfl⟩
      have nz : Q ≠ 0 := cosetPoint_ne_zero H e P hp 1
      rw [h] at hv
      cases eq : Q with
      | zero => exact nz eq
      | some x y p =>
        rw [eq] at hv
        have hc := at_const W p (1:K)
        rw [map_one] at hc
        have bad := finite_value_unique W hv hc
        norm_num at bad
    have b := free_length_lower W h₁ h₂ h₃ (cosetPoint H c P) (cosetPoint_injective H c P hp)
      (cosetPoint_ne_zero H c P hp) F k hreg hn (fun i => hf.1 _ ⟨i,rfl⟩)
    have card := cosetPoint_ncard H hi c P hp
    rw [Set.ncard_range_of_injective (cosetPoint_injective H c P hp),Nat.card_eq_fintype_card] at card
    exact card ▸ (b.trans hd')
  · intro hh
    obtain ⟨F,_,hreg,ha,hb⟩ := exists_free_coset_separator_with_fraction W h₁ h₂ h₃ hq H hi c e hd P hp
    exact ⟨F,_,⟨ha,hb⟩,hreg,hh⟩

end OrbitSeven
