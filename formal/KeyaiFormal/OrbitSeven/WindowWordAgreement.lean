import KeyaiFormal.OrbitSeven.BivariateBucketAgreement
import KeyaiFormal.OrbitSeven.WindowSpectralColumn
import KeyaiFormal.OrbitSeven.WindowMassNumbers

noncomputable section
namespace OrbitSeven.WindowWordAgreement
open Finset KeyaiFormal StandardOrder IntervalParameters RectangleTransfer

private instance std_n : NeZero n := ⟨by decide⟩
private instance std_p : NeZero p := ⟨by decide⟩

/-- The canonical residue of the chosen w-bit window, with offset 0 at
the least significant bit. -/
def word (w s : ℕ) (x : ZMod p) : ZMod (2^w) := (WindowCells.window s w x.val : ℕ)

private def A : ℝ := 8*(2+Real.log p)
private def B : ℝ := 8*(2+Real.log ((2:ℝ)^224))
private def base : ℝ := 4*Real.sqrt p*(2+Real.log n)/((n:ℝ)-1)

private theorem hA : 0≤A := by
  have l := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (show 1≤p by decide))
  dsimp only [A]; linarith

private theorem hB : 1≤B := by
  have l := Real.log_nonneg (show (1:ℝ)≤2^224 by norm_num)
  dsimp only [B]; linarith

private theorem mass32 (s : ℕ) (hs : s≤224) (r : ZMod (2^32)) :
    (∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*word 32 s x)) a‖) ≤ A*B := by
  have t := WindowSpectrum.column_mass p s 32 r
  apply t.trans
  change A*_ ≤ A*B
  apply mul_le_mul_of_nonneg_left _ hA
  split_ifs
  · exact hB
  · dsimp only [B]
    have le : (2^s:ℕ) ≤ 2^224 := Nat.pow_le_pow_right (by decide) hs
    have l := Real.log_le_log (show (0:ℝ)<(2^s:ℕ) by positivity)
      (by exact_mod_cast le : ((2^s:ℕ):ℝ) ≤ (2:ℝ)^224)
    linarith

private theorem mass64 (r : ZMod (2^64)) :
    (∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*word 64 0 x)) a‖) ≤ A := by
  change (∑ a : ZMod p, ‖ft (WindowSpectrum.column p 0 64 r) a‖) ≤ 8*(2+Real.log p)
  simpa only [if_true,mul_one] using WindowSpectrum.column_mass p 0 64 r

private theorem score_from_columns (w s t : ℕ) (X Y : ZMod n → ZMod p) (K R ε:ℝ)
    (hk : 0≤K) (rad : Real.sqrt ((((2^w)*(2^w):ℕ):ℝ)-1)/2 ≤ R)
    (mx : ∀ r : ZMod (2^w), ∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*word w s x)) a‖ ≤ K)
    (my : ∀ r : ZMod (2^w), ∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*word w t x)) a‖ ≤ K)
    (mixed : ∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j, ‖moment X Y a b j‖≤4*Real.sqrt p)
    (lim : base*K^2*R<ε) (dec : ZMod (2^w) × ZMod (2^w) → Bool) :
    let h := (CubicOrbitAgreement.hits (fun k => dec (word w s (X k),word w t (Y k))) : ℝ)
    h/((n:ℝ)-1)-1/2 < ε ∧ (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < ε := by
  let raw := 4*Real.sqrt p*(2+Real.log n)*K*K*(Real.sqrt ((((2^w)*(2^w):ℕ):ℝ)-1)/2)
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by decide)
  have den := sub_pos.mpr hn
  have ln := Real.log_nonneg hn.le
  have nb : 0≤base := div_nonneg (mul_nonneg (by positivity) (by linarith)) den.le
  have raw0 : 0≤raw := by dsimp only [raw]; positivity
  have lt : raw/((n:ℝ)-1) < ε := by
    apply lt_of_le_of_lt _ lim
    calc
      raw/((n:ℝ)-1) = base*K^2*(Real.sqrt ((((2^w)*(2^w):ℕ):ℝ)-1)/2) := by
        dsimp only [raw,base]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rad (mul_nonneg nb (sq_nonneg _))
  have le : raw/(n:ℝ) ≤ raw/((n:ℝ)-1) :=
    div_le_div_of_nonneg_left raw0 den (by linarith)
  have score := BucketPairTransfer.bucket_pair_agreement (show 1<n by decide)
    (show Odd n from ⟨(n-1)/2,by decide⟩) X Y (word w s) (word w t) K K
    (4*Real.sqrt p) hk hk (by positivity) mx my mixed dec
  dsimp only at score ⊢
  dsimp only [raw] at lt le
  rw [←mul_div_assoc] at lt le
  exact ⟨score.1.trans_lt lt,score.2.trans_lt (le.trans_lt lt)⟩

/-- Every Boolean readout of two independently positioned 32-bit windows
has excess less than 2⁻⁴⁵ under the stated mixed-moment hypothesis. -/
theorem window32_lt (X Y : ZMod n → ZMod p) (sx sy : ℕ) (hsx : sx≤224) (hsy : sy≤224)
    (mixed : ∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j, ‖moment X Y a b j‖≤4*Real.sqrt p)
    (dec : ZMod (2^32) × ZMod (2^32) → Bool) :
    let h := (CubicOrbitAgreement.hits (fun k => dec (word 32 sx (X k),word 32 sy (Y k))) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^45 ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^45 := by
  apply score_from_columns 32 sx sy X Y (A*B) (2^31) _ (mul_nonneg hA (le_trans (by norm_num) hB))
    _ (mass32 sx hsx) (mass32 sy hsy) mixed _ dec
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply Real.sqrt_le_iff.mpr
    norm_num
  · rw [mul_pow]
    simpa only [A,B,base,mul_assoc] using WindowMassNumbers.window_bounds.1

/-- Every Boolean readout of the low 64 bits of each coordinate has excess
less than 2⁻³⁴ under the same raw mixed-moment hypothesis. -/
theorem low64_lt (X Y : ZMod n → ZMod p)
    (mixed : ∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j, ‖moment X Y a b j‖≤4*Real.sqrt p)
    (dec : ZMod (2^64) × ZMod (2^64) → Bool) :
    let h := (CubicOrbitAgreement.hits (fun k => dec (word 64 0 (X k),word 64 0 (Y k))) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^34 ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^34 := by
  apply score_from_columns 64 0 0 X Y A (2^63) _ hA _ mass64 mass64 mixed _ dec
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply Real.sqrt_le_iff.mpr
    norm_num
  · exact WindowMassNumbers.window_bounds.2.1

end OrbitSeven.WindowWordAgreement
