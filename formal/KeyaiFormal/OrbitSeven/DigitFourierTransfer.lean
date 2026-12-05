import KeyaiFormal.OrbitSeven.IntervalFourierMass
import KeyaiFormal.OrbitSeven.IndicatorScoreTransfer
import KeyaiFormal.OrbitSeven.OffGridFourierMass

noncomputable section
namespace OrbitSeven.DigitFourier
open Finset KeyaiFormal IntervalFourier

/-- Frequency of a T-periodic Fourier basis function after choosing the
canonical integer representative modulo p. No relation between p and T is needed. -/
def basis (p T : ℕ) [NeZero p] [NeZero T] (c : ZMod T) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar (c*(x.val : ZMod T))

private theorem basis_eq_wave {p T : ℕ} [NeZero p] [NeZero T] (c : ZMod T) :
    basis p T c = OffGrid.wave p ((c.val:ℝ)/T) := by
  funext x
  unfold basis OffGrid.wave
  have e := ZMod.stdAddChar_coe (N:=T) ((c.val:ℤ)*(x.val:ℤ))
  push_cast at e ⊢
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  congr 1; ring

theorem basis_mass {p T : ℕ} [NeZero p] [NeZero T] (c : ZMod T) :
    (∑ s ∈ univ.erase (0:ZMod p), ‖ft (basis p T c) s‖) ≤ 8*(2+Real.log p) := by
  rw [basis_eq_wave]
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun _ _ _ => norm_nonneg _)).trans
    (OffGrid.wave_mass p ((c.val:ℝ)/T))

private theorem expand {p T : ℕ} [NeZero p] [NeZero T]
    (f : ZMod T → ℂ) (j : ZMod p) :
    ft (fun x : ZMod p => f (x.val : ZMod T)) j =
      ∑ c : ZMod T, ft f c * ft (basis p T c) j := by
  rw [ProofsC44.ft_eq]
  conv_lhs => enter [2,2,x,1]; rw [ProofsC44.inversion f (x.val : ZMod T)]
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [ProofsC44.ft_eq (basis p T c) j]
  simp only [basis]
  simp_rw [mul_assoc (ft f c)]
  rw [←mul_sum]
  ring

/-- Column ℓ¹ estimates for off-grid characters transfer to any interval
of the period T, including intervals crossing a multiple of p. -/
theorem pulled_interval_mass_on {p T : ℕ} [NeZero p] [NeZero T] (J : Finset (ZMod p))
    (a : ZMod T) (L : ℕ) (len : L ≤ T) (A : ℝ) (nonneg : 0≤A)
    (column : ∀ c : ZMod T, (∑ j ∈ J, ‖ft (basis p T c) j‖) ≤ A) :
    (∑ j ∈ J, ‖ft (fun x : ZMod p => indicator T a L (x.val : ZMod T)) j‖) ≤
      (2+Real.log T)*A := by
  let f := indicator T a L
  change (∑ j ∈ J, ‖ft (fun x : ZMod p => f (x.val : ZMod T)) j‖) ≤ _
  simp_rw [expand]
  calc
    _ ≤ ∑ j ∈ J, ∑ c : ZMod T, ‖ft f c‖ * ‖ft (basis p T c) j‖ :=
      sum_le_sum (fun j _ => (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul])))
    _ = ∑ c : ZMod T, ‖ft f c‖ * ∑ j ∈ J, ‖ft (basis p T c) j‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ c : ZMod T, ‖ft f c‖*A := sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (column c) (norm_nonneg _))
    _ = (∑ c : ZMod T, ‖ft f c‖)*A := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (ft_total_mass_le T a L len) nonneg

theorem pulled_interval_mass {p T : ℕ} [NeZero p] [NeZero T]
    (a : ZMod T) (L : ℕ) (len : L ≤ T) (A : ℝ) (nonneg : 0≤A)
    (column : ∀ c : ZMod T, (∑ j ∈ univ.erase (0:ZMod p), ‖ft (basis p T c) j‖) ≤ A) :
    (∑ j ∈ univ.erase (0:ZMod p), ‖ft (fun x : ZMod p => indicator T a L (x.val : ZMod T)) j‖) ≤
      (2+Real.log T)*A := pulled_interval_mass_on _ a L len A nonneg column

/-- Total Fourier mass after pulling a periodic interval back along
canonical representatives. This estimate includes frequency zero. -/
theorem pulled_interval_total {p T : ℕ} [NeZero p] [NeZero T] (a : ZMod T)
    (L : ℕ) (len : L ≤ T) :
    (∑ j : ZMod p, ‖ft (fun x : ZMod p => indicator T a L (x.val : ZMod T)) j‖) ≤
      (2+Real.log T)*(8*(2+Real.log p)) := by
  apply pulled_interval_mass_on univ a L len
  · have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    linarith [Real.log_nonneg hp]
  · intro c
    rw [basis_eq_wave]
    exact OffGrid.wave_mass p _

/-- The natural-number bit is exactly upper-half membership after reducing
the *canonical* field representative modulo its binary period. -/
theorem upper_half (j v : ℕ) :
    indicator (2^(j+1)) ((2^j : ℕ) : ZMod (2^(j+1))) (2^j) (v : ZMod (2^(j+1))) =
      (if v.testBit j then (1:ℂ) else 0) := by
  let q := 2^j
  let T := 2^(j+1)
  have qp : 0<q := pow_pos (by decide) _
  have period : T=q+q := by dsimp only [T,q]; rw [pow_succ,Nat.mul_two]
  have pos : 0<T := pow_pos (by decide) _
  have small := Nat.mod_lt v pos
  have mem : (v : ZMod T) ∈ (range q).image (fun i : ℕ => (q:ZMod T)+(i:ZMod T)) ↔ q≤v%T := by
    constructor
    · intro h
      obtain ⟨i,hi,ei⟩ := mem_image.mp h
      have lt : q+i<T := by have := mem_range.mp hi; omega
      rw [←Nat.cast_add] at ei
      have val := congrArg ZMod.val ei
      rw [ZMod.val_natCast_of_lt lt,ZMod.val_natCast] at val
      omega
    · intro h
      refine mem_image.mpr ⟨v%T-q,mem_range.mpr (by omega),?_⟩
      rw [←Nat.cast_add,Nat.add_sub_of_le h,ZMod.natCast_mod]
  have bit : (v%T).testBit j = v.testBit j := by simp [T]
  have iff : v.testBit j = true ↔ q≤v%T := by
    rw [←bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    change (v%T)/q%2=1 ↔ q≤v%T
    by_cases h : q≤v%T
    · have div : (v%T)/q=1 := by
        apply Nat.le_antisymm
        · have := (Nat.div_lt_iff_lt_mul qp).mpr (show v%T<2*q by omega); omega
        · exact (Nat.le_div_iff_mul_le qp).mpr (by simpa using h)
      simp [div,h]
    · simp [Nat.div_eq_of_lt (by omega : v%T<q),h]
  unfold indicator
  exact if_congr (mem.trans iff.symm) rfl rfl

/-- Either possible value of a digit is a half-period interval. -/
theorem digit_value_total (p j : ℕ) [NeZero p] (b : Bool) :
    (∑ k : ZMod p, ‖ft (fun x : ZMod p => if x.val.testBit j = b then (1:ℂ) else 0) k‖) ≤
      (2+Real.log (2^(j+1):ℕ))*(8*(2+Real.log p)) := by
  let q : ℕ := 2^j
  let T : ℕ := 2^(j+1)
  have per : T=q+q := by dsimp only [T,q]; rw [pow_succ,Nat.mul_two]
  have lo : q≤T := per ▸ Nat.le_add_right ..
  cases b
  · have low (v : ℕ) :
        indicator T 0 q (v:ZMod T) = if v.testBit j = false then (1:ℂ) else 0 := by
      have mem : (v:ZMod T) ∈ (range q).image (fun i : ℕ => (0:ZMod T)+(i:ZMod T)) ↔ v%T<q := by
        simp only [zero_add,mem_image,mem_range]
        constructor
        · rintro ⟨i,hi,h⟩
          have hh := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (hi.trans_le lo),ZMod.val_natCast] at hh
          rwa [←hh]
        · intro h
          exact ⟨v%T,h,ZMod.natCast_mod ..⟩
      have bit : (v%T).testBit j=v.testBit j := by simp [T]
      have iff : v.testBit j=false ↔ v%T<q := by
        rw [←bit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
        change ¬(v%T)/q%2=1 ↔ v%T<q
        have qp : 0<q := pow_pos (by decide) _
        have lt := Nat.mod_lt v (show 0<T by omega)
        by_cases h : v%T<q
        · simp [Nat.div_eq_of_lt h,h]
        · have d : (v%T)/q=1 := by
            have u := (Nat.div_lt_iff_lt_mul qp).mpr (show v%T<2*q by omega)
            have l := (Nat.le_div_iff_mul_le qp).mpr (show 1*q≤v%T by omega)
            omega
          simp [d,h]
      exact if_congr (mem.trans iff.symm) rfl rfl
    simp_rw [←low]
    exact pulled_interval_total 0 q lo
  · simp_rw [←upper_half]
    exact pulled_interval_total (q:ZMod T) q lo

/-- Uniform column and mixed-character bounds imply a directly quantified
agreement bound for any Boolean decoder of one fixed ordinate digit. -/
theorem digit_score {p n : ℕ} [NeZero p] [NeZero n]
    (hn : 1<n) (odd : Odd n) (j : ℕ) (Y : ZMod n → ZMod p)
    (A C : ℝ) (ha : 0≤A) (hc : 0≤C)
    (column : ∀ c : ZMod (2^(j+1)), (∑ s ∈ univ.erase (0:ZMod p), ‖ft (basis p (2^(j+1)) c) s‖) ≤ A)
    (cancel : ∀ s : ZMod p, s≠0 → ∀ t, ‖twistedSum Y s t‖≤C) (d : Bool → Bool) :
    let h := (CubicOrbitAgreement.hits (d ∘ (fun k : ZMod n => (Y k).val.testBit j)) : ℝ)
    let D := ((2+Real.log (2^(j+1):ℕ))*A)*((2+Real.log n)*C)
    h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
      (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ) := by
  let T := 2^(j+1)
  let q := 2^j
  let f (x : ZMod p) := indicator T (q:ZMod T) q (x.val:ZMod T)
  have sq : q≤T := by dsimp only [q,T]; rw [pow_succ]; omega
  have mass := pulled_interval_mass (p:=p) (T:=T) (q:ZMod T) q sq A ha column
  have le := ProofsWT.weilTransfer n p Y f sigmaC C cancel
  rw [ProofsWT.sum_sigma_erase odd,norm_zero,mul_zero,zero_add] at le
  dsimp only
  apply SignedObservation.indicator_score_transfer hn odd _ _
  simp_rw [←upper_half]
  apply le.trans
  calc
    _ ≤ (C*((2+Real.log T)*A))*(2+Real.log n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left mass hc) (ProofsWT.sum_ft_sigma_le odd)
        (sum_nonneg (fun _ _ => norm_nonneg _))
        (mul_nonneg hc ((sum_nonneg (fun _ _ => norm_nonneg _)).trans mass))
    _ = _ := by dsimp only [T]; ring

/-- For any binary position, a single fixed digit of the canonical
ordinate has bounded excess agreement, provided the mixed sums cancel.
The full-input inequality allows the origin to be answered correctly for free. -/
def OrdinateDigitAgreement : Prop :=
  ∀ {p n : ℕ} [NeZero p] [NeZero n], 1 < n → Odd n →
    ∀ (j : ℕ) (Y : ZMod n → ZMod p) (C : ℝ), 0 ≤ C →
    (∀ s : ZMod p, s ≠ 0 → ∀ t, ‖twistedSum Y s t‖ ≤ C) →
    ∀ d : Bool → Bool,
      let h := (CubicOrbitAgreement.hits (d ∘ (fun k : ZMod n => (Y k).val.testBit j)) : ℝ)
      let D := ((2+Real.log (2^(j+1):ℕ))*(8*(2+Real.log p)))*((2+Real.log n)*C)
      h/((n:ℝ)-1)-1/2 ≤ D/((n:ℝ)-1) ∧
        (h+1)/(n:ℝ)-((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ)

theorem ordinate_digit_agreement : OrdinateDigitAgreement := by
  intro p n _ _ hn odd j Y C hc cancel d
  have hp : (1:ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have ha : 0 ≤ 8*(2+Real.log (p:ℝ)) := by
    have := Real.log_nonneg hp
    linarith
  exact digit_score hn odd j Y _ C ha hc (fun c => basis_mass c) cancel d

end OrbitSeven.DigitFourier
