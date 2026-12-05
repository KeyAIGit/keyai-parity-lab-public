import KeyaiFormal.OrbitSeven.WindowCellMass
import KeyaiFormal.OrbitSeven.CanonicalCellScore
import KeyaiFormal.OrbitSeven.RectangleFourierTransfer

noncomputable section
namespace OrbitSeven.WindowPairAgreement
open Finset KeyaiFormal WindowCells IntervalParameters StandardOrder RectangleTransfer
private instance ne_std_n : NeZero n := ⟨by decide⟩
private instance ne_std_p : NeZero p := ⟨by decide⟩

/-- Fixed-width range for each of the two independently positioned windows. -/
abbrev Word := Fin (2^32)

def observe {n p : ℕ} (X Y : ZMod n → ZMod p) (sx sy : ℕ) (k : ZMod n) :
    Word × Word :=
  (⟨window sx 32 (X k).val,window_lt ..⟩,⟨window sy 32 (Y k).val,window_lt ..⟩)

private theorem log_bound {z:ℕ} (hz:0<z) (h: z≤2^256) : Real.log (z:ℝ) < 178 := by
  have upper := Real.log_le_log (by exact_mod_cast hz : (0:ℝ)<z)
    (by exact_mod_cast h : (z:ℝ)≤(2:ℝ)^256)
  rw [Real.log_pow] at upper
  norm_num1 at upper
  linarith [Real.log_two_lt_d9]

private theorem cell_mass (s : ℕ) (hs : s≤224) (z : Word) :
    (∑ k : ZMod p, ‖ft (fun x : ZMod p => if window s 32 x.val=z.val then (1:ℂ) else 0) k‖)
      ≤ 259200 := by
  have h := window_total p s 32 z.val z.isLt
  have lp := log_bound (show 0<p by decide) (show p≤2^256 by decide)
  have lt := log_bound (z:=2^(s+32)) (by positivity)
    (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ _ := h
    _ ≤ 180*(8*180 : ℝ) := by
      gcongr <;> linarith
    _ = _ := by norm_num

private theorem arithmetic :
    (2:ℝ)^63 * (259200^2 * ((4*Real.sqrt p)*(2+Real.log n))) / ((n:ℝ)-1)
      < 1/(2:ℝ)^19 := by
  have logn := log_bound (show 0<n by decide) (show n≤2^256 by decide)
  have den : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<n by decide))
  have sqrtp : Real.sqrt (p:ℝ) ≤ (2:ℝ)^128 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by exact_mod_cast (show p≤(2^128)^2 by decide)⟩
  have pref : (2:ℝ)^63*(259200^2*((4*Real.sqrt p)*(2+Real.log n))) ≤
      (2:ℝ)^63*(259200^2*((4*(2:ℝ)^128)*180)) := by gcongr; linarith
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right pref den.le)
  apply (div_lt_div_iff₀ den (by positivity)).mpr
  norm_num [StandardOrder.n]

/-- A mixed-moment bound suffices for any Boolean relabelling of a pair of
fixed 32-bit windows. The population includes all input indices, with the
punctured and full conventions stated separately. -/
theorem window_pair32 (X Y : ZMod n → ZMod p) (sx sy : ℕ) (hsx : sx≤224) (hsy : sy≤224)
    (moment_bound : ∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j,
      ‖moment X Y a b j‖ ≤ 4*Real.sqrt p) (d : Word × Word → Bool) :
    let h := (CubicOrbitAgreement.hits (d ∘ observe X Y sx sy) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^19 ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^19 := by
  have hn : 1<n := by decide
  have odd : Odd n := ⟨(n-1)/2,by decide⟩
  let Δ : ℝ := 259200^2*((4*Real.sqrt p)*(2+Real.log n))
  have hΔ : 0≤Δ := by dsimp [Δ]; positivity
  have cell (c : Word × Word) :
      ‖∑ k ∈ univ.erase (0:ZMod n),
         (if observe X Y sx sy k=c then (1:ℂ) else 0)*sigmaC k‖ ≤ Δ := by
    obtain ⟨cx,cy⟩ := c
    let u (x : ZMod p) : ℂ := if window sx 32 x.val=cx.val then 1 else 0
    let v (y : ZMod p) : ℂ := if window sy 32 y.val=cy.val then 1 else 0
    have eq (k : ZMod n) : (if observe X Y sx sy k=(cx,cy) then (1:ℂ) else 0) = u (X k)*v (Y k) := by
      have ek : observe X Y sx sy k=(cx,cy) ↔
          window sx 32 (X k).val=cx.val ∧ window sy 32 (Y k).val=cy.val :=
        Prod.ext_iff.trans (and_congr Fin.ext_iff Fin.ext_iff)
      rw [if_congr ek rfl rfl]
      by_cases hx : window sx 32 (X k).val=cx.val <;>
        by_cases hy : window sy 32 (Y k).val=cy.val <;> simp [u,v,hx,hy]
    simp_rw [eq]
    have transfer := rectangle_transfer odd X Y u v (4*Real.sqrt p) (by positivity) moment_bound
    apply transfer.trans
    change _ ≤ 259200^2*((4*Real.sqrt p)*(2+Real.log n))
    rw [pow_two]
    have lp : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn.le)
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith))
    exact mul_le_mul (cell_mass sx hsx cx) (cell_mass sy hsy cy) (sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
  have score := CellScore.canonical_cell_score hn odd (observe X Y sx sy) Δ hΔ cell d
  have hc : Fintype.card (Word × Word)/2=2^63 := by
    simp only [Fintype.card_prod,Word,Fintype.card_fin]
    decide
  simp only [hc,Nat.cast_pow,Nat.cast_ofNat] at score
  have num : (2:ℝ)^63*Δ/((n:ℝ)-1)<1/(2:ℝ)^19 := arithmetic
  have hf : (2:ℝ)^63*Δ/(n:ℝ) ≤ (2:ℝ)^63*Δ/((n:ℝ)-1) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hΔ) (sub_pos.mpr (by exact_mod_cast hn)) (by linarith)
  exact ⟨score.1.trans_lt num,score.2.trans_lt (hf.trans_lt num)⟩

end OrbitSeven.WindowPairAgreement
