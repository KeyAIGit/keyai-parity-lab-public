import KeyaiFormal.OrbitSeven.DigitFourierTransfer
import KeyaiFormal.OrbitSeven.RectangleFourierTransfer

noncomputable section
namespace OrbitSeven.PairedDigits
open Finset KeyaiFormal

def digitMass (p j : ℕ) : ℝ :=
  (2+Real.log (2^(j+1):ℕ))*(8*(2+Real.log p))

private theorem digitMass_nonneg {p : ℕ} [NeZero p] (j : ℕ) : 0 ≤ digitMass p j := by
  unfold digitMass
  positivity

/-- A binary pair has four cells. Arbitrary relabelling is controlled
by half the sum of their signed discrepancies on balanced inputs. -/
private theorem four_cells {n : ℕ} [NeZero n] (odd : Odd n)
    (S : ZMod n → Bool × Bool) (d : Bool × Bool → Bool) (D : ℝ)
    (bounds : ∀ b, ‖∑ k ∈ univ.erase (0:ZMod n),
      (if S k=b then (1:ℂ) else 0)*sigmaC k‖ ≤ D) :
    ‖∑ k ∈ univ.erase (0:ZMod n), (if d (S k) then (1:ℂ) else 0)*sigmaC k‖ ≤ 2*D := by
  let T := univ.erase (0:ZMod n)
  let a (k : ZMod n) : ℂ := if d (S k) then 1 else 0
  let w (b : Bool × Bool) : ℂ := if d b then 1 else -1
  have per (k : ZMod n) : (2*a k-1)*sigmaC k =
      ∑ b : Bool × Bool, w b*((if S k=b then (1:ℂ) else 0)*sigmaC k) := by
    rw [sum_eq_single (S k)]
    · cases e : d (S k) <;> norm_num [a,w,e]
    · intro b _ h; simp [Ne.symm h]
    · simp
  have eqn : (2:ℂ)*(∑ k ∈ T, a k*sigmaC k) =
      ∑ b : Bool × Bool, w b*(∑ k ∈ T, (if S k=b then (1:ℂ) else 0)*sigmaC k) := by
    calc
      _ = 2*(∑ k ∈ T, a k*sigmaC k)-(∑ k ∈ T, sigmaC k) := by
        rw [show (∑ k ∈ T, sigmaC k)=0 from ProofsWT.sum_sigma_erase odd,sub_zero]
      _ = _ := by
        simp only [mul_sum,←sum_sub_distrib]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        rw [←per]
        ring
  have h := norm_sum_le (univ : Finset (Bool×Bool)) (fun b =>
    w b*(∑ k ∈ T, (if S k=b then (1:ℂ) else 0)*sigmaC k))
  rw [←eqn,norm_mul] at h
  have one (b : Bool×Bool) : ‖w b‖ = 1 := by cases e : d b <;> simp [w,e]
  simp only [norm_mul,one,one_mul] at h
  have h' := h.trans (sum_le_sum (fun b _ => bounds b))
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat] at h'
  norm_num1 at h'
  rw [show ‖(2:ℂ)‖ = (2:ℝ) from Complex.norm_ofNat 2] at h'
  change ‖∑ k ∈ T, a k*sigmaC k‖ ≤ _
  linarith

/-- The two coordinate digits may have different positions. The mixed
moment estimate, including both coordinate axes, is an explicit premise. -/
def PairedDigitAgreement : Prop :=
  ∀ {p n : ℕ} [NeZero p] [NeZero n], 1<n → Odd n →
    ∀ (i j : ℕ) (X Y : ZMod n → ZMod p) (C : ℝ), 0≤C →
    (∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ t, ‖RectangleTransfer.moment X Y a b t‖ ≤ C) →
    ∀ d : Bool×Bool → Bool,
      let h := (CubicOrbitAgreement.hits (fun k => d ((X k).val.testBit i,(Y k).val.testBit j)) : ℝ)
      let D := 2*(digitMass p i * digitMass p j)*(C*(2+Real.log n))
      h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
        (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ)

theorem paired_digit_agreement : PairedDigitAgreement := by
  intro p n _ _ hn odd i j X Y C hc cancel d
  let S (k : ZMod n) := ((X k).val.testBit i,(Y k).val.testBit j)
  let L := digitMass p i * digitMass p j
  let B := C*(2+Real.log n)
  have bounds (b : Bool × Bool) :
      ‖∑ k ∈ univ.erase (0:ZMod n), (if S k=b then (1:ℂ) else 0)*sigmaC k‖ ≤ L*B := by
    let u (x : ZMod p) : ℂ := if x.val.testBit i=b.1 then 1 else 0
    let v (x : ZMod p) : ℂ := if x.val.testBit j=b.2 then 1 else 0
    have per (k : ZMod n) : (if S k=b then (1:ℂ) else 0)=u (X k)*v (Y k) := by
      rcases b with ⟨s,t⟩
      by_cases h : (X k).val.testBit i=s <;> by_cases q : (Y k).val.testBit j=t <;> simp [S,u,v,h,q]
    simp_rw [per]
    apply (RectangleTransfer.rectangle_transfer odd X Y u v C hc cancel).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (DigitFourier.digit_value_total p i b.1) (DigitFourier.digit_value_total p j b.2)
          (sum_nonneg (fun _ _ => norm_nonneg _)) (digitMass_nonneg i))
      (by positivity)
  have score := four_cells odd S d (L*B) bounds
  have transfer := SignedObservation.indicator_score_transfer hn odd (d ∘ S) (2*(L*B)) score id
  simpa only [Function.comp_def, id_eq, mul_assoc,L,B,S] using transfer

end OrbitSeven.PairedDigits
