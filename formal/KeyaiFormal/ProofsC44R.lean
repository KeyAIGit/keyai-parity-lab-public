import KeyaiFormal.ProofsC44
import Mathlib
import KeyaiFormal.StatementsC44R
import KeyaiFormal.ProofsC44d
/-! Cardinality bounds for frequency sets from lattice arguments and Parseval. -/

namespace KeyaiFormal.ProofsC44R

open KeyaiFormal Finset
lemma card_window (B : ℕ) : (window B).card = 2 * B + 1 := by
  unfold window
  rw [Int.card_Icc]
  omega

theorem gammaJCard : KeyaiFormal.GammaJCard := by
  intro n _ lam hlam B
  have hprod : ((window B) ×ˢ (window B)).card = (2 * B + 1) ^ 2 := by
    rw [card_product, card_window, sq]
  refine ⟨?_, fun hB => ?_⟩
  · unfold GammaJ
    rw [← hprod]
    exact card_image_le
  · unfold GammaJ
    rw [← hprod]
    apply card_image_of_injOn
    rintro ⟨t1, t2⟩ ht ⟨s1, s2⟩ hs he
    simp only [coe_product, Set.mem_prod, mem_coe, window, mem_Icc] at ht hs
    simp only at he
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      simp at hlam
    have hd : ((t1 - s1 : ℤ) : ZMod n) + lam * ((t2 - s2 : ℤ) : ZMod n) = 0 := by
      have h : lam * (((t1 - s1 : ℤ) : ZMod n) + lam * ((t2 - s2 : ℤ) : ZMod n)) = 0 := by
        push_cast
        linear_combination he
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hlam0
      · exact h
    by_contra hne
    have hne' : ((t1 - s1 : ℤ), (t2 - s2 : ℤ)) ≠ (0, 0) := by
      intro h
      simp only [Prod.mk.injEq] at h
      apply hne
      rw [Prod.mk.injEq]
      exact ⟨by omega, by omega⟩
    have hN := ProofsC44d.normLemma n lam hlam _ _ hne' hd
    have hB' : (12 * (B : ℤ) ^ 2) < (n : ℤ) := by exact_mod_cast hB
    obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := ht
    obtain ⟨⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩ := hs
    set M : ℤ := 2 * (B : ℤ) with hM
    set x : ℤ := t1 - s1 with hx
    set y : ℤ := t2 - s2 with hy
    have hxl : -M ≤ x := by omega
    have hxu : x ≤ M := by omega
    have hyl : -M ≤ y := by omega
    have hyu : y ≤ M := by omega
    nlinarith [mul_nonneg (sub_nonneg.2 hxu) (sub_nonneg.2 hyu),
      mul_nonneg (neg_le_iff_add_nonneg.1 hxl) (neg_le_iff_add_nonneg.1 hyl),
      mul_nonneg (sub_nonneg.2 hxu) (neg_le_iff_add_nonneg.1 hxl),
      mul_nonneg (sub_nonneg.2 hyu) (neg_le_iff_add_nonneg.1 hyl)]

theorem heavySetSmall : KeyaiFormal.HeavySetSmall := by
  intro n _ w hw τ hτ
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set S := univ.filter (fun β : ZMod n => τ ≤ ‖ft w β‖ ^ 2) with hS
  calc τ * (S.card : ℝ) = ∑ _β ∈ S, τ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ β ∈ S, ‖ft w β‖ ^ 2 := sum_le_sum fun β hβ => (mem_filter.1 hβ).2
    _ ≤ ∑ β, ‖ft w β‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = (1 / (n : ℝ)) * ∑ x, ‖w x‖ ^ 2 := ProofsC44.parseval w
    _ ≤ (1 / (n : ℝ)) * ∑ _x : ZMod n, (1 : ℝ) := by
        gcongr with x
        exact pow_le_one₀ (norm_nonneg _) (hw x)
    _ = 1 := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
        field_simp
end KeyaiFormal.ProofsC44R
