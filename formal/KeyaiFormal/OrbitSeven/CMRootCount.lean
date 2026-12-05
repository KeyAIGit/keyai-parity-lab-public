import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/- Counting geometric coordinates over an algebraically closed field. -/
open Polynomial
namespace OrbitSeven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem power_fibre_card (n : ℕ) (hn : 0 < n) (c : K) (hc : c ≠ 0) :
    ({x : K | x^n = c} : Set K).ncard = n := by
  classical
  let p : K[X] := X^n-C c
  have h0 : p ≠ 0 := X_pow_sub_C_ne_zero hn c
  have hset : {x : K | x^n = c} = p.rootSet K := by
    ext x
    simp [Polynomial.mem_rootSet', p, X_pow_sub_C_ne_zero hn, sub_eq_zero]
  rw [hset, Set.ncard_eq_toFinset_card' _]
  have hsep : p.Separable := separable_X_pow_sub_C c (by exact_mod_cast hn.ne') hc
  simpa [p, natDegree_X_pow_sub_C] using
    (card_rootSet_eq_natDegree (K := K) hsep (IsAlgClosed.splits_domain _))

/-- Coordinates where the chord construction for a cube root z gives doubling. -/
def rotationPairs (b z : K) : Set (K × K) :=
  {p | (1+3*z)*p.1^3 = -4*b ∧ p.2^2 = p.1^3+b}

theorem rotationPairs_card (b z : K) (hb : b ≠ 0) (hz : z^2+z+1=0) :
    (rotationPairs b z).ncard = 6 := by
  have hden : 1+3*z ≠ 0 := by
    intro h
    have h7 : (7 : K) = 0 := by linear_combination 9*hz-(3*z+2)*h
    norm_num at h7
  let c := -4*b / (1+3*z)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hb) hden
  have hsum : c+b ≠ 0 := by
    intro h
    have he : c*(1+3*z) = -4*b := div_mul_cancel₀ _ hden
    have hbz : b*(z-1) = 0 := by linear_combination ((1+3*z)*h-he)/3
    have hz1 : z = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hbz).resolve_left hb)
    norm_num [hz1] at hz
  have eqsets : rotationPairs b z = ({x : K | x^3 = c} : Set K) ×ˢ {y : K | y^2 = c+b} := by
    ext ⟨x,y⟩
    change (_ ∧ _) ↔ (x^3 = c ∧ y^2 = c+b)
    have iffX : (1+3*z)*x^3 = -4*b ↔ x^3 = c := by
      dsimp only [c]
      rw [eq_div_iff hden, mul_comm]
    rw [iffX]
    constructor <;> rintro ⟨hx,hy⟩ <;> exact ⟨hx,by simpa [hx] using hy⟩
  rw [eqsets, Set.ncard_prod, power_fibre_card 3 (by decide) c hc,
    power_fibre_card 2 (by decide) (c+b) hsum]

end OrbitSeven
