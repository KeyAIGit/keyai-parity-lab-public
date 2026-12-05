import KeyaiFormal.OrbitSeven.DigitFourierTransfer

noncomputable section
namespace OrbitSeven.WindowCells
open Finset KeyaiFormal

/-- Value of a contiguous window of width w starting at position s in a
nonnegative integer, numbering the least significant bit zero. -/
def window (s w v : ℕ) : ℕ := v / 2^s % 2^w

theorem window_lt (s w v : ℕ) : window s w v < 2^w :=
  Nat.mod_lt _ (pow_pos (by decide) _)

/-- The integer representative of an input lies in the window cell z iff
its reduction to the window period belongs to the corresponding half-open
block of residues. Width zero gives the whole period. -/
theorem window_cell (s w z v : ℕ) (hz : z<2^w) :
    IntervalFourier.indicator (2^(s+w)) ((z*2^s:ℕ):ZMod (2^(s+w))) (2^s)
      (v:ZMod (2^(s+w))) = if window s w v=z then (1:ℂ) else 0 := by
  let a : ℕ := 2^s
  let b : ℕ := 2^w
  let T : ℕ := 2^(s+w)
  have per : T=a*b := pow_add 2 s w
  have pos : 0<a := pow_pos (by decide) _
  have cap : (z+1)*a ≤ T := by
    rw [per,Nat.mul_comm a b]
    exact Nat.mul_le_mul_right _ hz
  have div : (v%T)/a = window s w v := by
    rw [per,Nat.mod_mul_right_div_self]; rfl
  have mem : (v:ZMod T) ∈ (range a).image (fun i : ℕ => ((z*a:ℕ):ZMod T)+(i:ZMod T)) ↔
      window s w v=z := by
    rw [←div]
    constructor
    · intro h
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      have small := mem_range.mp hi
      rw [Nat.add_mul,Nat.one_mul] at cap
      have lt : z*a+i<T := by omega
      rw [←Nat.cast_add] at eq
      have hval := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt lt,ZMod.val_natCast] at hval
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.add_mul,Nat.one_mul]; omega
    · intro h
      have lo : z*a ≤ v%T := (Nat.le_div_iff_mul_le pos).mp h.ge
      have hi : v%T < (z+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      refine mem_image.mpr ⟨v%T-z*a,mem_range.mpr ?_,?_⟩
      · rw [Nat.add_mul,Nat.one_mul] at hi
        omega
      · rw [←Nat.cast_add,Nat.add_sub_of_le lo,ZMod.natCast_mod]
  exact if_congr mem rfl rfl

/-- Uniform in the value of the window and valid even when the period
exceeds p. The Fourier sum includes frequency zero. -/
theorem window_total (p s w z : ℕ) [NeZero p] (hz : z<2^w) :
    (∑ k : ZMod p, ‖ft (fun x : ZMod p => if window s w x.val=z then (1:ℂ) else 0) k‖) ≤
      (2+Real.log (2^(s+w):ℕ))*(8*(2+Real.log p)) := by
  simp_rw [←window_cell s w z _ hz]
  apply DigitFourier.pulled_interval_total
  rw [pow_add]
  exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)

end OrbitSeven.WindowCells
