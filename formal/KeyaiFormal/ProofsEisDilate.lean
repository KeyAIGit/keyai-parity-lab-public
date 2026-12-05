import Mathlib
import KeyaiFormal.StatementsEisDilate

/-! Eisenstein norms, fractions and reindexing finite sums. -/

namespace KeyaiFormal.ProofsEisDilate

open KeyaiFormal Finset

section Group

variable {A : Type*} [AddCommGroup A] [Fintype A]

lemma zsmul_congr {n : ℕ} (hA : Fintype.card A = n) {a b : ℤ}
    (h : (a : ZMod n) = (b : ZMod n)) (Q : A) : a • Q = b • Q := by
  rw [ZMod.intCast_eq_intCast_iff'] at h
  subst hA
  rw [← mod_card_zsmul, h, mod_card_zsmul]

lemma nsmul_congr {n : ℕ} (hA : Fintype.card A = n) {a b : ℕ}
    (h : (a : ZMod n) = (b : ZMod n)) (Q : A) : a • Q = b • Q := by
  have h' : ((a : ℤ) : ZMod n) = ((b : ℤ) : ZMod n) := by exact_mod_cast h
  have := zsmul_congr hA h' Q
  simpa only [natCast_zsmul] using this

lemma neZero_of_card {n : ℕ} (hA : Fintype.card A = n) : NeZero n :=
  ⟨by rw [← hA]; exact Fintype.card_ne_zero⟩

lemma eisAct_eq {n : ℕ} (hA : Fintype.card A = n) (φ : A → A) (lam : ZMod n)
    (hφ : ∀ Q, φ Q = lam.val • Q) (x : ℤ × ℤ) (Q : A) :
    eisAct φ x Q = (eisRed lam x).val • Q := by
  haveI := neZero_of_card hA
  rw [eisAct, hφ, ← natCast_zsmul, smul_smul, ← add_smul, ← natCast_zsmul]
  apply zsmul_congr hA
  simp [eisRed]

end Group

theorem substSum : KeyaiFormal.SubstSum := by
  intro A _ mα mβ mr hα hcomp F₁ F₂ W
  have h := hα.sum_comp (fun Q => F₁ Q * F₂ (mr Q) * W Q)
  simp only [hcomp] at h
  exact h.symm

theorem eisActRed : KeyaiFormal.EisActRed := by
  intro A _ _ n hA φ lam hφ x Q
  exact eisAct_eq hA φ lam hφ x Q

theorem eisActBij : KeyaiFormal.EisActBij := by
  intro A _ _ n _ hA φ lam hφ x hx
  have hfun : eisAct φ x = fun Q => (eisRed lam x).val • Q :=
    funext (eisAct_eq hA φ lam hφ x)
  rw [hfun, ← Finite.injective_iff_bijective]
  have key : ∀ R : A, ((eisRed lam x)⁻¹).val • ((eisRed lam x).val • R) = R := by
    intro R
    rw [smul_smul]
    conv_rhs => rw [← one_nsmul R]
    apply nsmul_congr hA
    push_cast
    simp [ZMod.natCast_val, inv_mul_cancel₀ hx]
  intro P Q hPQ
  have h := congrArg (fun R => ((eisRed lam x)⁻¹).val • R) hPQ
  simp only [key] at h
  exact h

theorem twoDilateSubst : KeyaiFormal.TwoDilateSubst := by
  intro A _ _ n _ hA φ lam hφ α β r hα hβ F₁ F₂ W
  refine substSum A (eisAct φ α) (eisAct φ β) (fun Q => r.val • Q)
    (eisActBij A n hA φ lam hφ α hα) ?_ F₁ F₂ W
  intro Q
  rw [eisAct_eq hA φ lam hφ α, eisAct_eq hA φ lam hφ β, smul_smul]
  apply nsmul_congr hA
  push_cast
  simp [ZMod.natCast_val, hβ]

section Lattice

lemma eisNorm_nonneg (a b : ℤ) : 0 ≤ eisNorm a b := by
  unfold eisNorm
  nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b]

lemma eisNorm_eq_zero {a b : ℤ} (h : eisNorm a b = 0) : a = 0 ∧ b = 0 := by
  unfold eisNorm at h
  have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hb : b = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hb2
  subst hb
  have ha2 : a ^ 2 = 0 := by nlinarith
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp ha2, rfl⟩

lemma eisNorm_mul (x y : ℤ × ℤ) :
    eisNorm (eisMul x y).1 (eisMul x y).2 = eisNorm x.1 x.2 * eisNorm y.1 y.2 := by
  simp only [eisNorm, eisMul]
  ring

lemma eisRed_mul {n : ℕ} {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) (x y : ℤ × ℤ) :
    eisRed lam (eisMul x y) = eisRed lam x * eisRed lam y := by
  simp only [eisRed, eisMul]
  push_cast
  linear_combination (-(x.2 : ZMod n) * (y.2 : ZMod n)) * hlam

lemma eisRed_sub {n : ℕ} (lam : ZMod n) (x y : ℤ × ℤ) :
    eisRed lam (x - y) = eisRed lam x - eisRed lam y := by
  simp only [eisRed, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma eisNorm_sub_le (u v : ℤ × ℤ) :
    eisNorm (u - v).1 (u - v).2 ≤ 2 * eisNorm u.1 u.2 + 2 * eisNorm v.1 v.2 := by
  have hpar : eisNorm (u - v).1 (u - v).2 =
      2 * eisNorm u.1 u.2 + 2 * eisNorm v.1 v.2 - eisNorm (u.1 + v.1) (u.2 + v.2) := by
    simp only [eisNorm, Prod.fst_sub, Prod.snd_sub]
    ring
  have := eisNorm_nonneg (u.1 + v.1) (u.2 + v.2)
  linarith

end Lattice

theorem eisNormIdeal : KeyaiFormal.EisNormIdeal := by
  intro n lam hlam x hx
  have hdvd : (n : ℤ) ∣ eisNorm x.1 x.2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold eisRed at hx
    unfold eisNorm
    push_cast
    linear_combination ((x.1 : ZMod n) - (x.2 : ZMod n) * lam - (x.2 : ZMod n)) * hx +
      (x.2 : ZMod n) ^ 2 * hlam
  refine ⟨hdvd, fun hlt => ?_⟩
  have h0 : eisNorm x.1 x.2 = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt (eisNorm_nonneg _ _) hlt hdvd
  obtain ⟨h1, h2⟩ := eisNorm_eq_zero h0
  exact Prod.ext h1 h2

theorem eisFracInj : KeyaiFormal.EisFracInj := by
  intro n lam hlam r h α β α' β' hβ hβ' hNα hNβ hNα' hNβ' hh
  have hred : eisRed lam (eisMul α β' - eisMul α' β) = 0 := by
    rw [eisRed_sub, eisRed_mul hlam, eisRed_mul hlam, hβ, hβ']
    ring
  have h0 : 0 ≤ h := le_trans (eisNorm_nonneg _ _) hNα
  have hu : eisNorm (eisMul α β').1 (eisMul α β').2 ≤ h ^ 2 := by
    rw [eisNorm_mul, sq]
    exact mul_le_mul hNα hNβ' (eisNorm_nonneg _ _) h0
  have hv : eisNorm (eisMul α' β).1 (eisMul α' β).2 ≤ h ^ 2 := by
    rw [eisNorm_mul, sq]
    exact mul_le_mul hNα' hNβ (eisNorm_nonneg _ _) h0
  have hN : eisNorm (eisMul α β' - eisMul α' β).1 (eisMul α β' - eisMul α' β).2 < n := by
    have := eisNorm_sub_le (eisMul α β') (eisMul α' β)
    linarith
  have hz := (eisNormIdeal n lam hlam _ hred).2 hN
  exact sub_eq_zero.mp hz

end KeyaiFormal.ProofsEisDilate
