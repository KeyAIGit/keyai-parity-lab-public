import KeyaiFormal.Statements

/-! Counting agreement after multiplication by a nonzero sign. -/

namespace KeyaiFormal.ProofsF3F4a

open Finset KeyaiFormal

theorem relabel : KeyaiFormal.Relabel := by
  intro X _ sigma c b P hc hs
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [hs x]
  have hne : c x ≠ 0 := by
    rcases hc x with h | h <;> rw [h] <;> decide
  exact ⟨fun h => mul_left_cancel₀ hne h, fun h => by rw [h]⟩

end KeyaiFormal.ProofsF3F4a
