import KeyaiFormal.OrbitSeven.WindowCellMass
import KeyaiFormal.OrbitSeven.CanonicalCellScore
import KeyaiFormal.OrbitSeven.DigitParameterBounds

noncomputable section
namespace OrbitSeven.SingleWindow
open Finset KeyaiFormal WindowCells IntervalParameters StandardOrder

private instance : NeZero p := ⟨by decide⟩
private instance : NeZero n := ⟨by decide⟩

/-- The finite label of one window in a canonical coordinate representative. -/
def windowLabel (s w : ℕ) (v : ZMod p) : Fin (2^w) :=
  ⟨window s w v.val, window_lt ..⟩

/-- An arbitrary Boolean relabelling of any fixed window fully contained in
the 256-bit representation. The mixed moment bound for the ordinate map is
an explicit hypothesis. The second bound awards a correct answer at zero. -/
def SingleWindowAgreement : Prop :=
  ∀ (s w : ℕ), w ≤ 64 → s+w ≤ 256 → ∀ Y : ZMod n → ZMod p,
    (∀ a : ZMod p, a ≠ 0 → ∀ j, ‖twistedSum Y a j‖ ≤ 4*Real.sqrt p) →
    ∀ d : Fin (2^w) → Bool,
      let h := (CubicOrbitAgreement.hits (fun k => d (windowLabel s w (Y k))) : ℝ)
      h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^37 ∧
        (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^37

theorem single_window_agreement : SingleWindowAgreement := by
  intro s w width size Y mixed d
  have hn : 1<n := by decide
  have odd : Odd n := ⟨m,parameters.2.1⟩
  let T : ℕ := 2^(s+w)
  let L : ℝ := 8*(2+Real.log p)*(2+Real.log T)
  let Δ : ℝ := 4*Real.sqrt p*(2+Real.log n)*L
  let S (k : ZMod n) := windowLabel s w (Y k)
  have hL : 0≤L := by dsimp only [L]; positivity
  have nonneg : 0≤Δ := by dsimp only [Δ]; positivity
  have cell (c : Fin (2^w)) :
      ‖∑ k ∈ univ.erase (0:ZMod n),
         (if S k=c then (1:ℂ) else 0)*sigmaC k‖ ≤ Δ := by
    let f (x : ZMod p) : ℂ := if window s w x.val=c.val then 1 else 0
    have mass : (∑ a ∈ univ.erase (0:ZMod p), ‖ft f a‖) ≤ L := by
      apply (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => norm_nonneg _)).trans
      exact (window_total p s w c.val c.isLt).trans_eq (by dsimp only [L,T]; ring)
    have tr := ProofsWT.weilTransfer n p Y f sigmaC (4*Real.sqrt p) mixed
    rw [ProofsWT.sum_sigma_erase odd,norm_zero,mul_zero,zero_add] at tr
    have per (k : ZMod n) : (if S k=c then (1:ℂ) else 0) = f (Y k) :=
      if_congr (Fin.ext_iff) rfl rfl
    simp_rw [per]
    apply tr.trans
    calc
      _ ≤ (4*Real.sqrt p*L)*(2+Real.log n) :=
        mul_le_mul (mul_le_mul_of_nonneg_left mass (by positivity))
          (ProofsWT.sum_ft_sigma_le odd) (sum_nonneg (fun _ _ => norm_nonneg _))
          (mul_nonneg (by positivity) hL)
      _ = Δ := by dsimp only [Δ]; ring
  have score := CellScore.canonical_cell_score hn odd S Δ nonneg cell d
  have count : 2^w/2 ≤ (2:ℕ)^63 := by
    have hw : 2^w ≤ (2:ℕ)^64 := Nat.pow_le_pow_right (by decide) width
    omega
  have countR : ((2^w/2:ℕ):ℝ) ≤ (2:ℝ)^63 := by exact_mod_cast count
  have den : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have small : Δ/((n:ℝ)-1) < 1/(2:ℝ)^100 :=
    (DigitParameters.standard_digit_bounds T (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide)))
      (Nat.pow_le_pow_right (by decide) size)).1
  have num : ((2^w/2:ℕ):ℝ)*Δ/((n:ℝ)-1) < 1/(2:ℝ)^37 := by
    calc
      _ ≤ (2:ℝ)^63*Δ/((n:ℝ)-1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right countR nonneg) den.le
      _ = (2:ℝ)^63*(Δ/((n:ℝ)-1)) := mul_div_assoc ..
      _ < (2:ℝ)^63*(1/(2:ℝ)^100) := mul_lt_mul_of_pos_left small (by positivity)
      _ = _ := by norm_num
  have full : ((2^w/2:ℕ):ℝ)*Δ/(n:ℝ) ≤ ((2^w/2:ℕ):ℝ)*Δ/((n:ℝ)-1) :=
    div_le_div_of_nonneg_left (by positivity) den (by linarith)
  simp only [Fintype.card_fin] at score
  exact ⟨score.1.trans_lt num,score.2.trans_lt (full.trans_lt num)⟩

end OrbitSeven.SingleWindow
