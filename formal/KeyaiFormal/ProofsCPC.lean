import Mathlib
import KeyaiFormal.StatementsCPC

/-! Digit weights and support obstructions for cyclic convolution inverses. -/

namespace KeyaiFormal.ProofsCPC

open Finset KeyaiFormal

lemma cpcWt_two_pow_sub_one (n : ℕ) : cpcWt (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [cpcWt]
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + 1) - 1 = 1 + 2 * (2 ^ n - 1) := by
      rw [pow_succ]
      omega
    unfold cpcWt at ih ⊢
    rw [e, Nat.digits_add 2 (by norm_num) 1 _ (by norm_num) (Or.inl one_ne_zero), List.sum_cons,
      ih, add_comm]

lemma cpcWt_two_pow_sub_two (n : ℕ) (hn : 1 ≤ n) : cpcWt (2 ^ n - 2) = n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [cpcWt]
  · have h2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have e : 2 ^ (m + 1) - 2 = 0 + 2 * (2 ^ m - 1) := by
      rw [pow_succ]
      omega
    have hne : 2 ^ m - 1 ≠ 0 := by omega
    have ih := cpcWt_two_pow_sub_one m
    unfold cpcWt at ih ⊢
    rw [e, Nat.digits_add 2 (by norm_num) 0 _ (by norm_num) (Or.inr hne), List.sum_cons, ih]
    omega

theorem binWeightTop : KeyaiFormal.BinWeightTop := fun n hn =>
  ⟨cpcWt_two_pow_sub_one n, cpcWt_two_pow_sub_two n hn⟩

lemma rel_neg {K : Type*} [Field K] {N : ℕ} {c₀ c₁ c₂ : K} {g : ZMod N → K}
    (hg : ∀ k : ZMod N, c₀ * g k + c₁ * g (k - 1) + c₂ * g (k - 2) = if k = 0 then 1 else 0)
    {j : ℕ} (hj0 : 0 < j) (hjN : j < N) :
    c₀ * g (-(j : ZMod N)) + c₁ * g (-((j + 1 : ℕ) : ZMod N))
      + c₂ * g (-((j + 2 : ℕ) : ZMod N)) = 0 := by
  have hk : (-(j : ZMod N)) ≠ 0 := by
    rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hj0 hjN
  have e1 : -(j : ZMod N) - 1 = -((j + 1 : ℕ) : ZMod N) := by
    push_cast
    ring
  have e2 : -(j : ZMod N) - 2 = -((j + 2 : ℕ) : ZMod N) := by
    push_cast
    ring
  have := hg (-(j : ZMod N))
  rwa [if_neg hk, e1, e2] at this

lemma zeros_propagate {K : Type*} [Field K] {N : ℕ} {c₀ c₁ c₂ : K} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    {g : ZMod N → K}
    (hg : ∀ k : ZMod N, c₀ * g k + c₁ * g (k - 1) + c₂ * g (k - 2) = if k = 0 then 1 else 0)
    (h1 : g (-1) = 0) (h2 : g (-2) = 0) (j : ℕ) (hj : j + 2 ≤ N) :
    g (-((j + 1 : ℕ) : ZMod N)) = 0 ∧ g (-((j + 2 : ℕ) : ZMod N)) = 0 := by
  induction j with
  | zero => exact ⟨by simpa using h1, by simpa using h2⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    refine ⟨b, ?_⟩
    by_cases hc2 : c₂ = 0
    ·
      have hc1 : c₁ ≠ 0 := hc.resolve_right (fun h => h hc2)
      have r := rel_neg hg (j := j + 2) (by omega) (by omega)
      rw [b, hc2, mul_zero, zero_add, zero_mul, add_zero] at r
      exact (mul_eq_zero.mp r).resolve_left hc1
    ·
      have r := rel_neg hg (j := j + 1) (by omega) (by omega)
      rw [a, b, mul_zero, mul_zero, zero_add, zero_add] at r
      exact (mul_eq_zero.mp r).resolve_left hc2

theorem cyclicQuadInverseTop : KeyaiFormal.CyclicQuadInverseTop := by
  intro K _ N hN c₀ c₁ c₂ hc g hg
  by_contra hcon
  have h1 : g (-1) = 0 := by
    by_contra h
    exact hcon (Or.inl h)
  have h2 : g (-2) = 0 := by
    by_contra h
    exact hcon (Or.inr h)
  have h0 : g 0 = 0 := by
    have := (zeros_propagate hc hg h1 h2 (N - 2) (by omega)).2
    rwa [show N - 2 + 2 = N by omega, ZMod.natCast_self, neg_zero] at this
  have := hg 0
  rw [if_pos rfl, zero_sub, zero_sub, h0, h1, h2, mul_zero, mul_zero, mul_zero, add_zero,
    add_zero] at this
  exact zero_ne_one this

def specV {K : Type*} [Field K] {N : ℕ} [NeZero N] (φ : ZMod N × ZMod N → K) (ξ : K)
    (i : ZMod N) : K :=
  ∑ j : ZMod N, φ (i, j) * ξ ^ j.val

lemma pow_val_add {K : Type*} [Monoid K] {N : ℕ} [NeZero N] {ξ : K} (hξ : ξ ^ N = 1)
    (a b : ZMod N) : ξ ^ (a + b).val = ξ ^ a.val * ξ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) N, pow_add, pow_mul, hξ, one_pow, mul_one]

lemma val_one_of_lt {N : ℕ} (hN : 1 < N) : (1 : ZMod N).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]

lemma val_neg_natCast {N : ℕ} [NeZero N] {m : ℕ} (hm0 : 0 < m) (hm : m < N) :
    (-(m : ZMod N)).val = N - m := by
  have hne : (m : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hm0 hm
  rw [ZMod.neg_val, if_neg hne, ZMod.val_cast_of_lt hm]

theorem specV_relation {K : Type*} [Field K] {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (σ h : ZMod N × ZMod N → K)
    (hconv : ∀ k : ZMod N × ZMod N,
      ∑ a : ZMod N × ZMod N, σ a * h (k - a) = if k = 0 then 1 else 0)
    (hsupp : ∀ i j : ZMod N, σ (i, j) ≠ 0 → i.val ≤ 2 ∧ j.val ≤ 2)
    (ξ : K) (hξ : ξ ^ N = 1) (k : ZMod N) :
    specV σ ξ 0 * specV h ξ k + specV σ ξ 1 * specV h ξ (k - 1) + specV σ ξ 2 * specV h ξ (k - 2)
      = if k = 0 then 1 else 0 := by

  have step1 : ∑ f : ZMod N, (∑ a : ZMod N × ZMod N, σ a * h ((k, f) - a)) * ξ ^ f.val
      = ∑ i : ZMod N, specV σ ξ i * specV h ξ (k - i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [specV]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Fintype.sum_equiv (Equiv.subRight j) _ _ (fun f => ?_)
    simp only [Equiv.subRight_apply, Prod.mk_sub_mk]
    have e : ξ ^ f.val = ξ ^ (f - j).val * ξ ^ j.val := by
      rw [← pow_val_add hξ, sub_add_cancel]
    rw [e]
    ring

  have step2 : ∑ f : ZMod N, (if ((k, f) : ZMod N × ZMod N) = 0 then (1 : K) else 0) * ξ ^ f.val
      = if k = 0 then 1 else 0 := by
    by_cases hk : k = 0
    · subst hk
      simp [Prod.mk_eq_zero]
    · simp [Prod.mk_eq_zero, hk]

  have v1 : (1 : ZMod N).val = 1 := val_one_of_lt (by omega)
  have v2 : (2 : ZMod N).val = 2 := ZMod.val_ofNat_of_lt (show 2 < N by omega)
  have h01 : (0 : ZMod N) ≠ 1 := fun e => by
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, v1] at this
    omega
  have h02 : (0 : ZMod N) ≠ 2 := fun e => by
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, v2] at this
    omega
  have h12 : (1 : ZMod N) ≠ 2 := fun e => by
    have := congrArg ZMod.val e
    rw [v1, v2] at this
    omega
  have step3 : ∑ i : ZMod N, specV σ ξ i * specV h ξ (k - i)
      = specV σ ξ 0 * specV h ξ k + specV σ ξ 1 * specV h ξ (k - 1)
        + specV σ ξ 2 * specV h ξ (k - 2) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (ZMod N)))]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, sub_zero, add_assoc]
    · intro i _ hi
      have hs : specV σ ξ i = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_contra hne
        have hv := (hsupp i j (left_ne_zero_of_mul hne)).1
        apply hi
        have hi' : ((i.val : ℕ) : ZMod N) = i := ZMod.natCast_zmod_val i
        rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with e | e | e
        · rw [← hi', e]
          simp
        · rw [← hi', e]
          simp
        · rw [← hi', e]
          simp
      rw [hs, zero_mul]
  rw [← step3, ← step1, ← step2]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [hconv (k, f)]

theorem sliceInverseWeight : KeyaiFormal.SliceInverseWeight := by
  intro K _ n hn σ h hconv hsupp ξ hξ hs
  have hN : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hrel := specV_relation (N := 2 ^ n) (by omega) σ h hconv hsupp ξ hξ
  have hR := cyclicQuadInverseTop K (2 ^ n) (by omega) (specV σ ξ 0) (specV σ ξ 1) (specV σ ξ 2)
    hs (specV h ξ) hrel
  have hW := binWeightTop n (by omega)
  rcases hR with h1 | h2
  · obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine ⟨-1, f, left_ne_zero_of_mul hf, ?_⟩
    have hv : (-1 : ZMod (2 ^ n)).val = 2 ^ n - 1 := by
      simpa using val_neg_natCast (N := 2 ^ n) (m := 1) (by norm_num) (by omega)
    rw [hv, hW.1]
    omega
  · obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    refine ⟨-2, f, left_ne_zero_of_mul hf, ?_⟩
    have hv : (-2 : ZMod (2 ^ n)).val = 2 ^ n - 2 := by
      simpa using val_neg_natCast (N := 2 ^ n) (m := 2) (by norm_num) (by omega)
    rw [hv, hW.2]
    omega

end KeyaiFormal.ProofsCPC
