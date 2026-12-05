import Mathlib.RingTheory.Localization.Away.Basic

/-! Exact denominator orders for a regular nonunit in a commutative ring. -/
namespace OrbitSeven.PoleTest

variable {R : Type*} [CommRing R]

def PoleAtMost (t : R) (d : ℕ) (f : Localization.Away t) : Prop :=
  ∃ g : R, algebraMap R _ g = algebraMap R _ t ^ d * f

theorem poleAtMost_zero (t : R) (d : ℕ) : PoleAtMost t d 0 :=
  ⟨0, by simp⟩

theorem poleAtMost_iff_of_clears_to_unit {t : R}
    (ht : t ∈ nonZeroDivisors R) (hn : ¬ IsUnit t)
    {f : Localization.Away t} {N : ℕ} {v : R}
    (hv : IsUnit v)
    (hN : algebraMap R _ t ^ N * f = algebraMap R _ v) (d : ℕ) :
    PoleAtMost t d f ↔ N ≤ d := by
  let ι := algebraMap R (Localization.Away t)
  have inj : Function.Injective ι := IsLocalization.injective _
    (Submonoid.powers_le.mpr ht : Submonoid.powers t ≤ nonZeroDivisors R)
  change ι t ^ N * f = ι v at hN
  constructor
  · rintro ⟨g, hg⟩
    change ι g = ι t ^ d * f at hg
    by_contra! hlt
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    have hdiv : t ∣ v := by
      refine ⟨t ^ k * g, inj ?_⟩
      calc
        ι v = ι t ^ N * f := hN.symm
        _ = ι (t * (t ^ k * g)) := by
          rw [hk, pow_succ, pow_add, map_mul, map_mul, map_pow, hg]
          ac_rfl
    exact hn (isUnit_of_dvd_unit hdiv hv)
  · intro hle
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨t ^ k * v, ?_⟩
    change ι (t ^ k * v) = ι t ^ d * f
    rw [hk, map_mul, map_pow, ← hN, pow_add]
    ac_rfl

end OrbitSeven.PoleTest
