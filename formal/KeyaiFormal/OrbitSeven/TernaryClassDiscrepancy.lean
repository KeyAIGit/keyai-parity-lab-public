import KeyaiFormal.OrbitSeven.PartitionDiscrepancy

namespace OrbitSeven.TernaryClassDiscrepancy
open PairObservation PartitionDiscrepancy
variable {m : ℕ}

def weight : Option Bool → ℤ
  | none => 0
  | some false => 1
  | some true => -1

/-- Positive label on the first list, negative label on the second. -/
def correlation (e o : Fin m → Option Bool) : ℤ := ∑ i, (weight (e i)-weight (o i))

private theorem sum_weight (f : Fin m → Option Bool) :
    ∑ i, weight (f i) = (population f (some false):ℤ) - population f (some true) := by
  classical
  have one (i : Fin m) : weight (f i) =
      (if f i=some false then 1 else 0 : ℤ) - (if f i=some true then 1 else 0 : ℤ) := by
    cases h : f i with
    | none => simp [weight]
    | some b => cases b <;> decide
  simp only [one,Finset.sum_sub_distrib,Finset.sum_boole,population]

private theorem envelope (z a b : ℤ) (all : z+a+b=0) :
    |z|+|a|+|b|=max (2*|z|) (|a-b|+|z|) := by
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  omega

/-- A three-symbol observation has an exact optimal score. The zero-class
imbalance and the single signed correlation suffice. The integer expression
is twice the excess over one correct label per pair. -/
theorem ternary_envelope (e o : Fin m → Option Bool) :
    let z := |disparity e o none|
    let C := |correlation e o|
    let U := max (2*z) (C+z)
    (∀ d : Option Bool → Bool, 2*(pairHits e o d:ℤ)-2*m ≤ U) ∧
    (∃ d : Option Bool → Bool, 2*(pairHits e o d:ℤ)-2*m = U) := by
  classical
  dsimp only
  have cancel : (∑ c,disparity e o c)=0 := by
    simp only [disparity,Finset.sum_sub_distrib,←Nat.cast_sum,total_population,sub_self]
  rw [Fintype.sum_option,Fintype.sum_bool] at cancel
  have corr : correlation e o = disparity e o (some false)-disparity e o (some true) := by
    unfold correlation
    rw [Finset.sum_sub_distrib,sum_weight,sum_weight]
    unfold disparity
    ring
  have exactMass : (∑ c,|disparity e o c|)=
      max (2*|disparity e o none|) (|correlation e o|+|disparity e o none|) := by
    rw [Fintype.sum_option,Fintype.sum_bool,corr]
    have mass := envelope (disparity e o none) (disparity e o (some false))
      (disparity e o (some true)) (by omega)
    omega
  rw [←exactMass]
  constructor
  · intro d
    rw [exact_score]
    apply Finset.sum_le_sum
    intro c _
    cases d c
    · exact le_abs_self _
    · exact neg_le_abs _
  · let d (c : Option Bool) := decide (disparity e o c<0)
    refine ⟨d,?_⟩
    rw [exact_score]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : disparity e o c<0
    · simp [d,h,abs_of_neg h]
    · simp [d,h,abs_of_nonneg (le_of_not_gt h)]

/-- For two-valued observations the zero imbalance vanishes identically;
the result bounds arbitrary Boolean relabellings without extra loss. -/
theorem binary_bound (e o : Fin m → Bool) (d : Bool → Bool) :
    2*(pairHits e o d:ℤ)-2*m ≤ |correlation (fun i => some (e i)) (fun i => some (o i))| := by
  let d' (c : Option Bool) : Bool := c.elim false d
  have b := (ternary_envelope (fun i => some (e i)) (fun i => some (o i))).1 d'
  simpa [d',pairHits,disparity,population,abs_nonneg] using b

end OrbitSeven.TernaryClassDiscrepancy
