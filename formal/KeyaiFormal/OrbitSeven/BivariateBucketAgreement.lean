import KeyaiFormal.OrbitSeven.BivariateBooleanMass
import KeyaiFormal.OrbitSeven.RectangleFourierTransfer
import KeyaiFormal.OrbitSeven.IndicatorScoreTransfer

noncomputable section
namespace OrbitSeven.BucketPairTransfer
open Finset KeyaiFormal BivariateBoolean RectangleTransfer
local notation "ec" => ZMod.stdAddChar

/-- The total Fourier mass of each pulled-back character is bounded per
axis. Arbitrary Boolean readouts of both bucket values are allowed.
Only the joint constant term cancels; frequencies on the axes remain. -/
def BucketPairAgreement : Prop :=
  ∀ {n p d e : ℕ} [NeZero n] [NeZero p] [NeZero d] [NeZero e], 1<n → Odd n →
    ∀ (X Y : ZMod n → ZMod p) (U : ZMod p → ZMod d) (V : ZMod p → ZMod e)
      (K₁ K₂ C : ℝ), 0≤K₁ → 0≤K₂ → 0≤C →
    (∀ r : ZMod d, ∑ a : ZMod p, ‖ft (fun x => ec (r*U x)) a‖ ≤ K₁) →
    (∀ s : ZMod e, ∑ a : ZMod p, ‖ft (fun x => ec (s*V x)) a‖ ≤ K₂) →
    (∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j : ZMod n, ‖moment X Y a b j‖ ≤ C) →
    ∀ dec : ZMod d × ZMod e → Bool,
    let h := (CubicOrbitAgreement.hits (fun k => dec (U (X k), V (Y k))) : ℝ)
    let D := C*(2+Real.log n)*K₁*K₂*Real.sqrt (((d*e:ℕ):ℝ)-1)/2
    h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ)

theorem bucket_pair_agreement : BucketPairAgreement := by
  intro n p d e _ _ _ _ hn odd X Y U V K₁ K₂ C h₁ h₂ hc xu yv mixed dec
  let A := univ.filter (fun v : ZMod d × ZMod e => dec v=true)
  let obs (k : ZMod n) := (U (X k), V (Y k))
  let T := univ.erase (0:ZMod n)
  let term (r : ZMod d × ZMod e) :=
    ∑ k ∈ T, (ec (r.1*U (X k)) * ec (r.2*V (Y k))) * sigmaC k
  let M := (K₁*K₂)*(C*(2+Real.log n))
  have lm : 0 ≤ C*(2+Real.log n) := by
    have l := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn.le)
    exact mul_nonneg hc (by linarith)
  have hm : 0≤M := mul_nonneg (mul_nonneg h₁ h₂) lm
  have term_le (r : ZMod d × ZMod e) : ‖term r‖≤M := by
    have z := rectangle_transfer odd X Y (fun x => ec (r.1*U x)) (fun x => ec (r.2*V x)) C hc mixed
    exact z.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (xu r.1) (yv r.2) (sum_nonneg fun _ _ => norm_nonneg _) h₁) lm)
  have zero : term 0 = 0 := by
    simp only [term,Prod.fst_zero,Prod.snd_zero,zero_mul,AddChar.map_zero_eq_one,one_mul]
    exact ProofsWT.sum_sigma_erase odd
  have expansion : (∑ k ∈ T, mark A (obs k)*sigmaC k) =
      ∑ r ∈ univ.erase (0:ZMod d × ZMod e), coeff (mark A) r * term r := by
    conv_lhs => enter [2,k,1]; rw [inversion (mark A) (obs k)]
    simp only [sum_mul]
    rw [sum_comm]
    have cut := sum_erase_add univ (fun r => coeff (mark A) r * term r) (mem_univ (0:ZMod d × ZMod e))
    simp only [zero,mul_zero,add_zero] at cut
    rw [cut]
    simp only [term,mul_sum,obs,mul_assoc]
  have mass := bivariate_boolean_mass d e A
  have bound : ‖∑ k ∈ T, mark A (obs k)*sigmaC k‖ ≤
      C*(2+Real.log n)*K₁*K₂*Real.sqrt (((d*e:ℕ):ℝ)-1)/2 := by
    rw [expansion]
    calc
      _ ≤ ∑ r ∈ univ.erase (0:ZMod d × ZMod e), ‖coeff (mark A) r‖*M :=
        (norm_sum_le _ _).trans (sum_le_sum (fun r _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (term_le r) (norm_nonneg _)))
      _ = _ := (sum_mul ..).symm
      _ ≤ Real.sqrt (((d*e:ℕ):ℝ)-1)/2 * M :=
        mul_le_mul_of_nonneg_right (mass.1.trans mass.2) hm
      _ = _ := by dsimp only [M]; ring
  have input : ‖∑ k ∈ univ.erase (0:ZMod n),
      (if dec (obs k) then (1:ℂ) else 0)*sigmaC k‖ ≤
      C*(2+Real.log n)*K₁*K₂*Real.sqrt (((d*e:ℕ):ℝ)-1)/2 := by
    simpa only [T,mark,A,mem_filter,mem_univ,true_and] using bound
  exact SignedObservation.indicator_score_transfer hn odd (fun k => dec (obs k)) _ input id

end OrbitSeven.BucketPairTransfer
