import KeyaiFormal.OrbitSeven.LargeSetParityPairs
import Mathlib.Tactic

namespace OrbitSeven.PartitionDiscrepancy
open PairObservation

variable {C : Type*} [Fintype C] [DecidableEq C] {m : ℕ}

/-- Cell counts for an entire list of marks with the same label. -/
def population (f : Fin m → C) (c : C) : ℕ :=
  (Finset.univ.filter (fun x => f x=c)).card

/-- Signed discrepancy is measured in counts, using the even list first. -/
def disparity (e o : Fin m → C) (c : C) : ℤ := (population e c : ℤ) - population o c

theorem total_population (f : Fin m → C) : ∑ c, population f c = m := by
  simpa [population] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m)) (Finset.univ : Finset C) f)

private theorem accepted (f : Fin m → C) (d : C → Bool) (b : Bool) :
    (Finset.univ.filter (fun j => d (f j)=b)).card = ∑ c, (if d c=b then population f c else 0) := by
  rw [←Finset.sum_filter]
  simpa only [population,Finset.mem_filter,Finset.mem_univ,true_and] using
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Finset.univ.filter (fun c => d c=b)) f).symm

private theorem score_by_cell (e o : Fin m → C) (d : C → Bool) :
    pairHits e o d = ∑ c, (if d c then population o c else population e c) := by
  unfold pairHits
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,accepted,accepted]
  simp only [Nat.cast_id]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  cases d c <;> simp

/-- No division or rounding: twice the excess over m equals the sum of
the signed discrepancies, orientated by the given decoder. -/
theorem exact_score (e o : Fin m → C) (d : C → Bool) :
    2*((pairHits e o d : ℕ):ℤ)-2*m = ∑ c, (if d c then -disparity e o c else disparity e o c) := by
  have cell (c : C) :
      2*((if d c then population o c else population e c : ℕ):ℤ) -
        ((population e c : ℤ)+population o c) =
        (if d c then -disparity e o c else disparity e o c) := by
    cases d c <;> simp [disparity] <;> ring
  have sums := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => cell c)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib,←Nat.cast_sum,←Nat.cast_sum,
    ←Nat.cast_sum,←score_by_cell,total_population,total_population] at sums
  linarith

/-- Any Boolean decoder has excess at most half the total absolute
discrepancy. An independently answered extra even mark contributes at most
one further hit. A uniform bound Δ per cell gives (#cells)·Δ in the doubled
inequality; the exact sum remains available for uneven partitions. -/
theorem absolute_and_uniform (e o : Fin m → C) (d : C → Bool) (origin : Bool)
    (Δ : ℤ) (bd : ∀ c, |disparity e o c| ≤ Δ) :
    let score := (pairHits e o d : ℤ)
    let full := score + (if origin = false then 1 else 0)
    let mass := ∑ c, |disparity e o c|
    2*score ≤ 2*m+mass ∧ 2*full ≤ 2*(m+1)+mass ∧
    2*score ≤ 2*m+(Fintype.card C:ℤ)*Δ ∧
    2*full ≤ 2*(m+1)+(Fintype.card C:ℤ)*Δ := by
  have exacts := exact_score e o d
  have h : (∑ c, (if d c then -disparity e o c else disparity e o c)) ≤ ∑ c, |disparity e o c| := by
    apply Finset.sum_le_sum
    intro c _
    cases d c
    · exact le_abs_self _
    · exact neg_le_abs _
  have uniform : (∑ c, |disparity e o c|) ≤ (Fintype.card C:ℤ)*Δ := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun c _ => bd c)
  dsimp only
  split_ifs <;> omega

/-- With a uniform per-cell estimate, only the smaller of the two groups
of cells selected by the decoder needs to be charged. A constant decoder
thus has exactly the baseline upper bound. -/
theorem smaller_class_bound (e o : Fin m → C) (d : C → Bool) (Δ : ℤ)
    (bd : ∀ c, |disparity e o c| ≤ Δ) :
    (pairHits e o d : ℤ) ≤ m +
      (min (Finset.univ.filter (fun c => d c=false)).card
        (Finset.univ.filter (fun c => d c=true)).card : ℕ)*Δ := by
  classical
  let A := Finset.univ.filter (fun c => d c=false)
  let B := Finset.univ.filter (fun c => d c=true)
  have cancel : (∑ c, disparity e o c)=0 := by
    simp only [disparity,Finset.sum_sub_distrib,←Nat.cast_sum,total_population,sub_self]
  have split (f : C → ℤ) : (∑ c ∈ A, f c)+(∑ c ∈ B, f c)=∑ c, f c := by
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    cases d c <;> simp
  have hz := (split (disparity e o)).trans cancel
  have ex := exact_score e o d
  have sided : (∑ c, if d c then -disparity e o c else disparity e o c) =
      (∑ c ∈ A, disparity e o c) - ∑ c ∈ B, disparity e o c := by
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    cases d c <;> simp
  rw [sided] at ex
  have amax : (∑ c ∈ A, disparity e o c) ≤ A.card*Δ := by
    simpa using Finset.sum_le_sum (s:=A) (fun c _ => (le_abs_self (disparity e o c)).trans (bd c))
  have bmax : -(∑ c ∈ B, disparity e o c) ≤ B.card*Δ := by
    simpa using Finset.sum_le_sum (s:=B) (fun c _ => (neg_le_abs (disparity e o c)).trans (bd c))
  change _ ≤ _ + (min A.card B.card : ℕ)*Δ
  rcases le_total A.card B.card with h|h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

end OrbitSeven.PartitionDiscrepancy
