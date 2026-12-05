import KeyaiFormal.OrbitSeven.IndicatorScoreTransfer
import KeyaiFormal.OrbitSeven.IntervalParameterBounds

noncomputable section
namespace OrbitSeven.CellScore
open Finset KeyaiFormal
universe u

/-- Uniform signed discrepancy for every cell bounds the excess agreement of
every Boolean relabelling. The neutral point is scored separately and may
always receive a free correct answer. The division by two on q is integral. -/
def CanonicalCellScore : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n], 1<n → Odd n →
    ∀ (S : ZMod n → ι) (Δ : ℝ), 0≤Δ →
    (∀ c, ‖∑ k ∈ univ.erase (0:ZMod n),
       (if S k=c then (1:ℂ) else 0)*sigmaC k‖ ≤ Δ) →
    ∀ d : ι → Bool,
      let h := (CubicOrbitAgreement.hits (d ∘ S) : ℝ)
      let D := ((Fintype.card ι / 2 : ℕ):ℝ)*Δ
      h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
        (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ)

theorem canonical_cell_score : CanonicalCellScore := by
  intro ι _ _ n _ hn odd S Δ hΔ cell d
  let T := univ.erase (0:ZMod n)
  let B (b : Bool) := univ.filter (fun c : ι => d c=b)
  let sumCell (c : ι) := ∑ k ∈ T, (if S k=c then (1:ℂ) else 0)*sigmaC k
  let sumGroup (b : Bool) := ∑ k ∈ T, (if d (S k)=b then (1:ℂ) else 0)*sigmaC k
  have group_eq (b : Bool) : sumGroup b=∑ c ∈ B b, sumCell c := by
    simp only [sumGroup,B,sumCell,sum_filter,ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single (S k)]
    · by_cases h : d (S k)=b <;> simp [h]
    · intro c _ h; simp [Ne.symm h]
    · simp
  have bd (b : Bool) : ‖sumGroup b‖ ≤ ((B b).card : ℝ)*Δ := by
    rw [group_eq]
    exact (norm_sum_le _ _).trans (by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=B b) (fun c _ => (show ‖sumCell c‖ ≤ Δ from cell c))))
  have cancel : sumGroup true= -sumGroup false := by
    apply eq_neg_of_add_eq_zero_left
    simp only [sumGroup,←sum_add_distrib]
    convert ProofsWT.sum_sigma_erase odd using 1
    apply sum_congr rfl
    intro k _
    cases d (S k) <;> simp
  have total : (B false).card+(B true).card=Fintype.card ι := by
    have h := card_filter_add_card_filter_not (s:=(univ : Finset ι)) (p:=fun c => d c=false)
    simpa [B,Bool.not_eq_false] using h
  have sided : ‖sumGroup true‖ ≤ ((min (B false).card (B true).card : ℕ):ℝ)*Δ := by
    rcases le_total (B false).card (B true).card with e|e
    · rw [min_eq_left e,cancel,norm_neg]; exact bd false
    · rw [min_eq_right e]; exact bd true
  have half : min (B false).card (B true).card ≤ Fintype.card ι/2 := by omega
  have halfR : ((min (B false).card (B true).card:ℕ):ℝ) ≤ ((Fintype.card ι/2 : ℕ):ℝ) := by exact_mod_cast half
  have bound := sided.trans (mul_le_mul_of_nonneg_right halfR hΔ)
  have out := SignedObservation.indicator_score_transfer hn odd (d ∘ S) _ bound id
  simpa only [Function.comp_def,id_eq] using out

/-- Arithmetic consequence of the verified one-interval and one-rectangle
bounds for at most 2^64 cells. This statement only accounts for the number
of cells; the analytic mixed-moment hypotheses enter the cell estimates. -/
theorem prefix_numeric_bounds :
    let p := IntervalParameters.p
    let n := StandardOrder.n
    (2:ℝ)^63*(4*Real.sqrt p*(1+Real.log p)*(2+Real.log n))/((n:ℝ)-1) < 1/(2:ℝ)^48 ∧
    (2:ℝ)^63*(4*Real.sqrt p*(2+Real.log p)^2*(2+Real.log n))/((n:ℝ)-1) < 1/(2:ℝ)^40 := by
  dsimp only
  obtain ⟨single,joint⟩ := IntervalParameters.standard_bounds
  constructor
  · rw [mul_div_assoc]
    calc
      _ < (2:ℝ)^63*(1/(2:ℝ)^111) := mul_lt_mul_of_pos_left single (by positivity)
      _ = _ := by norm_num
  · rw [mul_div_assoc]
    calc
      _ < (2:ℝ)^63*(1/(2:ℝ)^103) := mul_lt_mul_of_pos_left joint (by positivity)
      _ = _ := by norm_num

end OrbitSeven.CellScore
