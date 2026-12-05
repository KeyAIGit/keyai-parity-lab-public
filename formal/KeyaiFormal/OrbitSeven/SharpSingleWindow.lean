import KeyaiFormal.OrbitSeven.CyclicClassFourier
import KeyaiFormal.OrbitSeven.IndicatorScoreTransfer
import KeyaiFormal.OrbitSeven.WindowMassNumbers
import KeyaiFormal.OrbitSeven.WindowSpectralColumn

noncomputable section
namespace OrbitSeven.SingleWindowSpectrum
open Finset KeyaiFormal CyclicClassFourier WindowCells WindowSpectrum IntervalParameters StandardOrder

/-- Any Boolean decision on one cyclic bucket. The input character moments
are only required for one coordinate V and for nonzero coordinate frequencies. -/
theorem bucket_agreement {n p q : ℕ} [NeZero n] [NeZero p] [NeZero q]
    (hn : 1<n) (odd : Odd n) (V : ZMod n → ZMod p) (U : ZMod p → ZMod q)
    (C L : ℝ) (hc : 0≤C) (hL : 0≤L)
    (col : ∀ r : ZMod q, (∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*U x)) a‖) ≤ L)
    (mixed : ∀ a : ZMod p, a≠0 → ∀ j, ‖twistedSum V a j‖≤C)
    (dec : ZMod q → Bool) :
    let h := (CubicOrbitAgreement.hits (fun k => dec (U (V k))) : ℝ)
    let D := C*(2+Real.log n)*L*(Real.sqrt ((q:ℝ)-1)/2)
    h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ) := by
  let T := univ.erase (0:ZMod n)
  let A := univ.filter (fun x : ZMod q => dec x=true)
  let g (r : ZMod q) (x : ZMod p) := ZMod.stdAddChar (r*U x)
  let t (r : ZMod q) := ∑ k ∈ T, g r (V k)*sigmaC k
  let M := C*(2+Real.log n)*L
  have m0 : 0≤M := by
    have ln := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn.le)
    exact mul_nonneg (mul_nonneg hc (by linarith)) hL
  have bd (r : ZMod q) : ‖t r‖≤M := by
    have mass : (∑ a∈univ.erase (0:ZMod p), ‖ft (g r) a‖) ≤ L :=
      (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => norm_nonneg _)).trans (col r)
    have tr := ProofsWT.weilTransfer n p V (g r) sigmaC C mixed
    rw [ProofsWT.sum_sigma_erase odd,norm_zero,mul_zero,zero_add] at tr
    exact tr.trans ((mul_le_mul (mul_le_mul_of_nonneg_left mass hc) (ProofsWT.sum_ft_sigma_le odd)
      (sum_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg hc hL)).trans_eq (by dsimp only [M]; ring))
  have zero : t 0=0 := by
    simpa only [t,g,zero_mul,AddChar.map_zero_eq_one,one_mul,T] using ProofsWT.sum_sigma_erase odd
  have decomp : (∑ k ∈ T, classMark A (U (V k))*sigmaC k) =
      ∑ r ∈ univ.erase (0:ZMod q), ft (classMark A) r*t r := by
    conv_lhs => enter [2,k,1]; rw [ProofsC44.inversion (classMark A) (U (V k))]
    simp only [sum_mul]
    rw [sum_comm]
    have cut := sum_erase_add univ (fun r => ft (classMark A) r*t r) (mem_univ (0:ZMod q))
    simp only [zero,mul_zero,add_zero] at cut
    rw [cut]
    simp only [t,g,mul_sum,mul_assoc]
  have bound : ‖∑ k ∈ T, classMark A (U (V k))*sigmaC k‖ ≤ M*(Real.sqrt ((q:ℝ)-1)/2) := by
    rw [decomp]
    calc
      _ ≤ ∑ r ∈ univ.erase (0:ZMod q), ‖ft (classMark A) r‖*M :=
        (norm_sum_le _ _).trans (sum_le_sum (fun r _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bd r) (norm_nonneg _)))
      _ = _ := (sum_mul ..).symm
      _ ≤ (Real.sqrt ((q:ℝ)-1)/2)*M := mul_le_mul_of_nonneg_right ((class_mass A).1.trans (class_mass A).2) m0
      _ = _ := mul_comm ..
  have input : ‖∑ k ∈ univ.erase (0:ZMod n), (if dec (U (V k)) then (1:ℂ) else 0)*sigmaC k‖ ≤
      M*(Real.sqrt ((q:ℝ)-1)/2) := by
    simpa only [T,classMark,A,mem_filter,mem_univ,true_and] using bound
  exact SignedObservation.indicator_score_transfer hn odd (fun k => dec (U (V k))) _ input id

private instance : NeZero p := ⟨by decide⟩
private instance : NeZero n := ⟨by decide⟩

/-- Excess agreement of any Boolean rule on one 64-bit window, for every
offset in the 256-bit encoding. The complete mixed-sum estimate for Y is a premise. -/
def SharpSingleWindowAgreement : Prop :=
  ∀ (s : ℕ), s≤192 → ∀ Y : ZMod n → ZMod p,
    (∀ a : ZMod p, a≠0 → ∀ j, ‖twistedSum Y a j‖ ≤ 4*Real.sqrt p) →
    ∀ dec : ZMod (2^64) → Bool,
    let h := (CubicOrbitAgreement.hits (fun k => dec (window s 64 (Y k).val : ZMod (2^64))) : ℝ)
    h/((n:ℝ)-1)-1/2 < 1/(2:ℝ)^66 ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) < 1/(2:ℝ)^66

theorem sharp_single_window : SharpSingleWindowAgreement := by
  intro s hs Y mixed dec
  let A := 8*(2+Real.log p)
  let B := 8*(2+Real.log ((2:ℝ)^192))
  let C := 4*Real.sqrt (p:ℝ)
  let U (v : ZMod p) : ZMod (2^64) := window s 64 v.val
  have a0 : 0≤A := by dsimp only [A]; positivity
  have b0 : 0≤B := by dsimp only [B]; positivity
  have c0 : 0≤C := by dsimp only [C]; positivity
  have lcap : (if s=0 then 1 else 8*(2+Real.log (2^s:ℕ))) ≤ B := by
    split_ifs
    · dsimp only [B]; nlinarith [Real.log_nonneg (show (1:ℝ)≤2^192 by norm_num)]
    · dsimp only [B]
      have pw : (2:ℝ)^s ≤ 2^192 := pow_le_pow_right₀ (by norm_num) hs
      rw [Nat.cast_pow,Nat.cast_ofNat]
      gcongr
  have masses (r : ZMod (2^64)) :
      (∑ a : ZMod p, ‖ft (fun x => ZMod.stdAddChar (r*U x)) a‖) ≤ A*B :=
    (column_mass p s 64 r).trans (mul_le_mul_of_nonneg_left lcap a0)
  have hn : 1<n := by decide
  have score := bucket_agreement hn (show Odd n from ⟨m,parameters.2.1⟩) Y U C (A*B) c0 (mul_nonneg a0 b0) masses mixed dec
  have sroot : Real.sqrt (((2^64:ℕ):ℝ)-1)/2 ≤ (2:ℝ)^31 := by
    apply (div_le_iff₀ (by norm_num)).mpr
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num
  let D := C*(2+Real.log n)*(A*B)*(Real.sqrt (((2^64:ℕ):ℝ)-1)/2)
  have d0 : 0≤D := by dsimp only [D]; positivity
  have den : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have numeric := WindowMassNumbers.window_bounds.2.2
  have final : D/((n:ℝ)-1) < 1/(2:ℝ)^66 := by
    calc
      _ ≤ C*(2+Real.log n)*(A*B)*(2:ℝ)^31/((n:ℝ)-1) := by dsimp only [D]; gcongr
      _ = C*(2+Real.log n)/((n:ℝ)-1)*A*B*(2:ℝ)^31 := by ring
      _ < _ := numeric
  have full : D/(n:ℝ) ≤ D/((n:ℝ)-1) := div_le_div_of_nonneg_left d0 den (by linarith)
  exact ⟨score.1.trans_lt final,score.2.trans_lt (full.trans_lt final)⟩

end OrbitSeven.SingleWindowSpectrum
