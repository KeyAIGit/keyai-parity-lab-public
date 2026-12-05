import KeyaiFormal.StatementsC44G
import KeyaiFormal.ProofsF1
import KeyaiFormal.ProofsC44
import KeyaiFormal.ProofsC44d
import KeyaiFormal.ProofsF5b

/-! Sawtooth identities and bounds for finite Fourier sums. -/

namespace KeyaiFormal.ProofsC44G1

open KeyaiFormal Finset ProofsC44

local notation "𝐞" => ZMod.stdAddChar

section Fourier

variable {n : ℕ} [NeZero n]

lemma sum_zmod_val (F : ℕ → ℂ) : ∑ x : ZMod n, F x.val = ∑ j ∈ range n, F j := by
  refine Finset.sum_nbij (fun k : ZMod n => k.val) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_range.2 (ZMod.val_lt k)
  · intro a _ b _ hab
    exact ZMod.val_injective n hab
  · intro m hm
    exact ⟨(m : ZMod n), by simp, ZMod.val_cast_of_lt (by simpa using hm)⟩
  · intro k _
    rfl

omit [NeZero n] in

lemma weighted_geom (z : ℂ) (N : ℕ) :
    (z - 1) * ∑ j ∈ range N, (j : ℂ) * z ^ j = N * z ^ N - z * ∑ j ∈ range N, z ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

lemma rhoC_neg (k : ZMod n) : rhoC (-k) = - rhoC k := by
  have h0 : n ≠ 0 := NeZero.ne n
  by_cases hk : k = 0
  · subst hk
    simp [rhoC]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    haveI : NeZero k := ⟨hk⟩
    have hv : (-k).val = n - k.val := ZMod.val_neg_of_ne_zero k
    have hlt : k.val ≤ n := (ZMod.val_lt k).le
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h0
    simp only [rhoC, if_neg hk, if_neg hk', hv, Nat.cast_sub hlt]
    field_simp
    ring

lemma ft_rhoC_zero : ft (rhoC (n := n)) 0 = 0 := by
  rw [ft_eq]
  have h : ∑ k : ZMod n, rhoC k * 𝐞 (-(0 * k)) = ∑ k : ZMod n, rhoC k := by
    refine sum_congr rfl fun k _ => ?_
    simp
  rw [h]
  have h2 : ∑ k : ZMod n, rhoC k = ∑ k : ZMod n, rhoC (-k) :=
    (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun k => rhoC k)).symm
  simp_rw [rhoC_neg, sum_neg_distrib] at h2
  have h3 : ∑ k : ZMod n, rhoC k = 0 := by linear_combination h2 / 2
  rw [h3, mul_zero]

lemma rhoHat_closed (β : ZMod n) (hβ : β ≠ 0) :
    (𝐞 (-β) - 1) * ((n : ℂ) * ft (rhoC (n := n)) β) = 𝐞 (-β) + 1 := by
  set z := 𝐞 (-β) with hz
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hzpow : ∀ x : ZMod n, 𝐞 (-(β * x)) = z ^ x.val := by
    intro x
    rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    congr 1
    ring
  have hzn : z ^ n = 1 := by
    rw [hz, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hG : ∑ j ∈ range n, z ^ j = 0 := by
    rw [← sum_zmod_val (n := n) (fun j => z ^ j)]
    have h := sum_e (n := n) (-β)
    rw [if_neg (neg_ne_zero.2 hβ)] at h
    rw [← h]
    refine sum_congr rfl fun x _ => ?_
    rw [← hzpow]
    congr 1
    ring
  have hS : (z - 1) * ∑ j ∈ range n, (j : ℂ) * z ^ j = n := by
    rw [weighted_geom, hzn, hG]
    ring
  have hF : ∀ x : ZMod n, rhoC x * 𝐞 (-(β * x))
      = (2 / (n : ℂ)) * ((x.val : ℂ) * z ^ x.val) - z ^ x.val
        + (if x.val = 0 then 1 else 0) := by
    intro x
    rw [hzpow]
    by_cases hx : x = 0
    · subst hx
      simp [rhoC]
    · have hv : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).1 h)
      simp only [rhoC, if_neg hx, if_neg hv]
      field_simp
      ring
  rw [ft_eq]
  simp_rw [hF]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_zmod_val (n := n) (fun j => (j : ℂ) * z ^ j), sum_zmod_val (n := n) (fun j => z ^ j),
    sum_zmod_val (n := n) (fun j => if j = 0 then (1 : ℂ) else 0), hG]
  rw [sum_ite_eq' (range n) 0 (fun _ => (1 : ℂ))]
  rw [if_pos (mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne n)))]
  have e : (z - 1) * ((n : ℂ) * (1 / (n : ℂ) * (2 / (n : ℂ) * ∑ j ∈ range n, (j : ℂ) * z ^ j
      - 0 + 1))) = (2 / (n : ℂ)) * ((z - 1) * ∑ j ∈ range n, (j : ℂ) * z ^ j) + (z - 1) := by
    field_simp
    ring
  rw [e, hS]
  field_simp
  ring

lemma e_neg_intCast (t : ℤ) :
    𝐞 (-(t : ZMod n)) = Complex.exp (-2 * ↑Real.pi * Complex.I * (t : ℂ) / (n : ℂ)) := by
  rw [← Int.cast_neg, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma norm_rhoHat_mul (t : ℤ) (ht : (t : ZMod n) ≠ 0) :
    ‖ft (rhoC (n := n)) (t : ZMod n)‖ * ((n : ℝ) * |Real.sin (Real.pi * t / n)|)
      = |Real.cos (Real.pi * t / n)| := by
  have h := congrArg norm (rhoHat_closed (t : ZMod n) ht)
  rw [norm_mul, norm_mul, Complex.norm_natCast] at h
  have h1 : ‖𝐞 (-(t : ZMod n)) + 1‖ = 2 * |Real.cos (Real.pi * t / n)| := by
    rw [e_neg_intCast, add_comm, ProofsF5b.norm_one_add_exp]
  have h2 : ‖𝐞 (-(t : ZMod n)) - 1‖ = 2 * |Real.sin (Real.pi * t / n)| := by
    rw [e_neg_intCast]
    have e : Complex.exp (-2 * ↑Real.pi * Complex.I * (t : ℂ) / (n : ℂ))
        = Complex.exp (Complex.I * ((-2 * Real.pi * t / n : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    have e2 : -2 * Real.pi * (t : ℝ) / (n : ℝ) / 2 = -(Real.pi * t / n) := by ring
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, e2, Real.sin_neg, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    norm_num
  rw [h1, h2] at h
  linear_combination h / 2

lemma norm_rhoHat_le (t : ℕ) (ht1 : 1 ≤ t) (ht : 2 * t < n) :
    ‖ft (rhoC (n := n)) ((t : ℤ) : ZMod n)‖ ≤ 1 / (Real.pi * t) := by
  have htn : t < n := by omega
  have hne : ((t : ℤ) : ZMod n) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have h := norm_rhoHat_mul (n := n) (t : ℤ) hne
  push_cast at h
  rw [Int.cast_natCast]
  set y := Real.pi * (t : ℝ) / (n : ℝ) with hy
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have h2t : 2 * (t : ℝ) < n := by exact_mod_cast ht
  have hy0 : 0 < y := by positivity
  have hy1 : y < Real.pi / 2 := by
    rw [hy, div_lt_iff₀ hn]
    nlinarith [Real.pi_pos]
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
  have htan := Real.le_tan hy0.le hy1
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
  rw [abs_of_pos hsin, abs_of_pos hcos] at h
  set r := ‖ft (rhoC (n := n)) (t : ZMod n)‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hpt : Real.pi * (t : ℝ) = n * y := by
    rw [hy]
    field_simp
  rw [le_div_iff₀ (by positivity), hpt]
  have k1 : r * n * (y * Real.cos y) ≤ r * n * Real.sin y :=
    mul_le_mul_of_nonneg_left htan (by positivity)
  have k2 : (r * (n * y)) * Real.cos y ≤ 1 * Real.cos y := by nlinarith
  exact le_of_mul_le_mul_right k2 hcos

lemma ft_neg_conj (f : ZMod n → ℂ) (β : ZMod n) :
    (starRingEnd ℂ) (ft f β) = ft (fun k => (starRingEnd ℂ) (f k)) (-β) := by
  rw [ft_eq, ft_eq, map_mul, map_sum]
  congr 1
  · simp
  · refine sum_congr rfl fun x _ => ?_
    rw [map_mul, conj_e]
    congr 2
    ring

lemma ft_neg_of_odd (f : ZMod n → ℂ) (hf : ∀ k, f (-k) = - f k) (β : ZMod n) :
    ft f (-β) = - ft f β := by
  rw [ft_eq, ft_eq]
  have h : ∑ k : ZMod n, f k * 𝐞 (-(-β * k)) = ∑ k : ZMod n, f (-k) * 𝐞 (-(-β * -k)) :=
    (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun k => f k * 𝐞 (-(-β * k)))).symm
  rw [h]
  simp_rw [hf]
  rw [← mul_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have e : -(-β * -k) = -(β * k) := by ring
  rw [e, neg_mul]

lemma norm_rhoHat_neg (β : ZMod n) :
    ‖ft (rhoC (n := n)) (-β)‖ = ‖ft (rhoC (n := n)) β‖ := by
  rw [ft_neg_of_odd _ rhoC_neg, norm_neg]

lemma re_ft_eq_zero_of_odd (f : ZMod n → ℂ) (hr : ∀ k, (starRingEnd ℂ) (f k) = f k)
    (hf : ∀ k, f (-k) = - f k) (β : ZMod n) : (ft f β).re = 0 := by
  have h := ft_neg_conj f β
  simp_rw [hr] at h
  rw [ft_neg_of_odd f hf] at h
  have h2 := congrArg Complex.re h
  rw [Complex.conj_re, Complex.neg_re] at h2
  linarith

omit [NeZero n] in

lemma intCast_eq_iff_of_abs_lt (a b : ℤ) (h : |a - b| < n) : ((a : ZMod n) = b) ↔ a = b := by
  constructor
  · intro hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    have := Int.eq_zero_of_abs_lt_dvd hab (by rwa [abs_sub_comm])
    linarith
  · rintro rfl
    rfl

lemma cover_pm (hodd : Odd n) (β : ZMod n) :
    ∃ t : ℕ, t ≤ (n - 1) / 2 ∧ (β = ((t : ℤ) : ZMod n) ∨ β = -((t : ℤ) : ZMod n)) := by
  by_cases hv : β.val ≤ (n - 1) / 2
  · exact ⟨β.val, hv, Or.inl (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])⟩
  · refine ⟨n - β.val, ?_, Or.inr ?_⟩
    · obtain ⟨m, hm⟩ := hodd
      have := ZMod.val_lt β
      omega
    · rw [Int.cast_natCast, Nat.cast_sub (ZMod.val_lt β).le, ZMod.natCast_self,
        ZMod.natCast_zmod_val]
      ring

lemma sum_le_sum_pm (hodd : Odd n) (F : ZMod n → ℝ) (hF : ∀ β, 0 ≤ F β) :
    ∑ β, F β ≤ ∑ t ∈ range ((n - 1) / 2 + 1),
      (F ((t : ℤ) : ZMod n) + F (-((t : ℤ) : ZMod n))) := by
  set U1 := (range ((n - 1) / 2 + 1)).image (fun t : ℕ => ((t : ℤ) : ZMod n)) with hU1
  set U2 := (range ((n - 1) / 2 + 1)).image (fun t : ℕ => -((t : ℤ) : ZMod n)) with hU2
  have hsub : (univ : Finset (ZMod n)) ⊆ U1 ∪ U2 := by
    intro β _
    obtain ⟨t, ht, h | h⟩ := cover_pm hodd β
    · exact mem_union_left _ (mem_image.2 ⟨t, mem_range.2 (by omega), h.symm⟩)
    · exact mem_union_right _ (mem_image.2 ⟨t, mem_range.2 (by omega), h.symm⟩)
  calc ∑ β, F β ≤ ∑ β ∈ U1 ∪ U2, F β :=
        sum_le_sum_of_subset_of_nonneg hsub (fun β _ _ => hF β)
    _ ≤ ∑ β ∈ U1, F β + ∑ β ∈ U2, F β := by
        have h := sum_union_inter (s₁ := U1) (s₂ := U2) (f := F)
        have h' : 0 ≤ ∑ β ∈ U1 ∩ U2, F β := sum_nonneg fun β _ => hF β
        linarith
    _ ≤ ∑ t ∈ range ((n - 1) / 2 + 1), F ((t : ℤ) : ZMod n)
          + ∑ t ∈ range ((n - 1) / 2 + 1), F (-((t : ℤ) : ZMod n)) :=
        add_le_add (sum_image_le_of_nonneg fun _ _ => hF _)
          (sum_image_le_of_nonneg fun _ _ => hF _)
    _ = _ := by rw [← sum_add_distrib]

omit [NeZero n] in

lemma sum_inv_sq_add_le (K M : ℕ) (hKM : K ≤ M) :
    ∑ t ∈ Icc (K + 1) M, 1 / (t : ℝ) ^ 2 + 1 / ((M : ℝ) + 1 / 2) ≤ 1 / ((K : ℝ) + 1 / 2) := by
  induction M, hKM using Nat.le_induction with
  | base => rw [Icc_eq_empty (by omega), sum_empty, zero_add]
  | succ M hKM ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have key : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 + 1 / (((M + 1 : ℕ) : ℝ) + 1 / 2)
        ≤ 1 / ((M : ℝ) + 1 / 2) := by
      push_cast
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

omit [NeZero n] in

lemma sum_inv_sq_lt (K M : ℕ) :
    ∑ t ∈ Icc (K + 1) M, 1 / (t : ℝ) ^ 2 < 1 / ((K : ℝ) + 1 / 2) := by
  rcases le_or_gt K M with h | h
  · have h1 := sum_inv_sq_add_le K M h
    have h2 : 0 < 1 / ((M : ℝ) + 1 / 2) := by positivity
    linarith
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity

lemma norm_rhoHat_natAbs (s : ℤ) :
    ‖ft (rhoC (n := n)) (s : ZMod n)‖ = ‖ft (rhoC (n := n)) ((s.natAbs : ℤ) : ZMod n)‖ := by
  rcases Int.natAbs_eq s with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    rw [Int.cast_neg, norm_rhoHat_neg]

lemma l1_rho_le (hodd : Odd n) :
    ∑ β, ‖ft (rhoC (n := n)) β‖ ≤ 2 / Real.pi * (harmonic ((n - 1) / 2) : ℝ) := by
  set M := (n - 1) / 2 with hM
  have hn2M : 2 * M < n := by
    obtain ⟨m, hm⟩ := hodd
    omega
  refine (sum_le_sum_pm hodd _ fun _ => norm_nonneg _).trans ?_
  simp_rw [norm_rhoHat_neg]
  rw [sum_range_succ']
  have h0 : ft (rhoC (n := n)) (((0 : ℕ) : ℤ) : ZMod n) = 0 := by
    rw [Nat.cast_zero, Int.cast_zero, ft_rhoC_zero]
  rw [h0, norm_zero, add_zero, add_zero]
  have hH : (harmonic M : ℝ) = ∑ i ∈ range M, 1 / ((i : ℝ) + 1) := by
    unfold harmonic
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [one_div]
  rw [hH, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < M := mem_range.1 hi
  have hb := norm_rhoHat_le (n := n) (i + 1) (by omega) (by omega)
  have e : 2 / Real.pi * (1 / ((i : ℝ) + 1)) = 2 * (1 / (Real.pi * ((i + 1 : ℕ) : ℝ))) := by
    push_cast
    field_simp
  rw [e]
  linarith

end Fourier

lemma n_ne_two {n : ℕ} {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) : n ≠ 2 := by
  rintro rfl
  have h : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
  exact h lam hlam

theorem gSawtooth : KeyaiFormal.GSawtooth := by
  intro n _ lam hlam k
  have hn2 := n_ne_two hlam
  haveI : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  by_cases hk : k = 0
  · subst hk
    simp [g0, rhoC]
  have hl := ProofsF1.lam_ne_zero hlam
  have h1 : lam * k ≠ 0 := mul_ne_zero hl hk
  have h2 : lam ^ 2 * k ≠ 0 := mul_ne_zero (pow_ne_zero 2 hl) hk
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hg := ProofsF1.carrySign n hn2 lam hlam k hk
  rw [show g0 lam k = g lam k from if_neg hk, hg]
  simp only [rhoC, if_neg hk, if_neg h1, if_neg h2]
  rcases ProofsF1.carrySum n hn2 lam hlam k hk with h | h
  · rw [if_pos h]
    have hc : (k.val : ℂ) + (lam * k).val + (lam ^ 2 * k).val = n := by exact_mod_cast h
    push_cast
    field_simp
    linear_combination (-2) * hc
  · have hne : k.val + (lam * k).val + (lam ^ 2 * k).val ≠ n := by
      rw [h]
      have := (Fact.out : n.Prime).pos
      omega
    rw [if_neg hne]
    have hc : (k.val : ℂ) + (lam * k).val + (lam ^ 2 * k).val = 2 * n := by exact_mod_cast h
    push_cast
    field_simp
    linear_combination (-2) * hc

section Approx

variable {n : ℕ} [NeZero n]

noncomputable def PK (n : ℕ) [NeZero n] (K : ℕ) (y : ZMod n) : ℂ :=
  ∑ m ∈ (window K).erase 0, ft (rhoC (n := n)) (m : ZMod n) * 𝐞 ((m : ZMod n) * y)

omit [NeZero n] in
lemma mem_W {K : ℕ} {m : ℤ} : m ∈ (window K).erase 0 ↔ m ≠ 0 ∧ -(K : ℤ) ≤ m ∧ m ≤ K := by
  rw [mem_erase, window, mem_Icc]

lemma ft_PK_intCast (K : ℕ) (s : ℤ) (h1 : -(n : ℤ) < s - K) (h2 : s + K < n) :
    ft (PK n K) (s : ZMod n)
      = if s ∈ (window K).erase 0 then ft (rhoC (n := n)) (s : ZMod n) else 0 := by
  have e : PK n K = fun y => ∑ m ∈ (window K).erase 0,
      ft (rhoC (n := n)) (m : ZMod n) * 𝐞 ((fun m : ℤ => (m : ZMod n)) m * y) := rfl
  rw [e, ft_trig]
  have hc : ∀ m ∈ (window K).erase 0,
      ft (rhoC (n := n)) (m : ZMod n) * (if (m : ZMod n) = (s : ZMod n) then 1 else 0)
        = if m = s then ft (rhoC (n := n)) (s : ZMod n) else 0 := by
    intro m hm
    obtain ⟨_, hm1, hm2⟩ := mem_W.1 hm
    have hab : |m - s| < n := by
      rw [abs_lt]
      constructor <;> omega
    by_cases hms : m = s
    · subst hms
      simp
    · have hne : (m : ZMod n) ≠ s := fun h => hms ((intCast_eq_iff_of_abs_lt m s hab).1 h)
      simp [hne, hms]
  rw [sum_congr rfl hc, sum_ite_eq']

lemma tail_term_le (hodd : Odd n) (K : ℕ) (hK : 2 * K + 1 ≤ n) (s : ℤ)
    (hs1 : -(((n - 1) / 2 : ℕ) : ℤ) ≤ s) (hs2 : s ≤ (((n - 1) / 2 : ℕ) : ℤ)) :
    ‖ft (fun y => rhoC y - PK n K y) (s : ZMod n)‖ ^ 2
      ≤ if K < s.natAbs then (1 / (Real.pi * (s.natAbs : ℝ))) ^ 2 else 0 := by
  obtain ⟨q, hq⟩ := hodd
  have hM : (n - 1) / 2 = q := by omega
  rw [hM] at hs1 hs2
  rw [ft_sub, ft_PK_intCast K s (by omega) (by omega)]
  have hRHS : 0 ≤ if K < s.natAbs then (1 / (Real.pi * (s.natAbs : ℝ))) ^ 2 else 0 := by
    split_ifs
    · positivity
    · exact le_refl _
  by_cases hsW : s ∈ (window K).erase 0
  · rw [if_pos hsW, sub_self, norm_zero]
    simpa using hRHS
  rw [if_neg hsW, sub_zero]
  by_cases hs0 : s = 0
  · subst hs0
    rw [Int.cast_zero, ft_rhoC_zero, norm_zero]
    simp
  have hKs : K < s.natAbs := by
    by_contra hc
    apply hsW
    rw [mem_W]
    refine ⟨hs0, ?_, ?_⟩ <;> omega
  rw [if_pos hKs, norm_rhoHat_natAbs]
  have hb := norm_rhoHat_le (n := n) s.natAbs (by omega) (by omega)
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

lemma tail_rho_lt (hodd : Odd n) (K : ℕ) (hK : 2 * K + 1 ≤ n) :
    ∑ β, ‖ft (fun y => rhoC y - PK n K y) β‖ ^ 2
      < 2 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) := by
  set M := (n - 1) / 2 with hM
  set B : ℕ → ℝ := fun t => if K < t then (1 / (Real.pi * (t : ℝ))) ^ 2 else 0 with hB
  have hstep : ∀ t ∈ range (M + 1),
      ‖ft (fun y => rhoC y - PK n K y) ((t : ℤ) : ZMod n)‖ ^ 2
        + ‖ft (fun y => rhoC y - PK n K y) (-((t : ℤ) : ZMod n))‖ ^ 2 ≤ 2 * B t := by
    intro t ht
    have ht' : t ≤ M := Nat.lt_succ_iff.1 (mem_range.1 ht)
    have h1 := tail_term_le hodd K hK (t : ℤ) (by omega) (by omega)
    have h2 := tail_term_le hodd K hK (-(t : ℤ)) (by omega) (by omega)
    rw [Int.natAbs_natCast] at h1
    rw [Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg] at h2
    simp only [hB]
    linarith
  have hsum : ∑ t ∈ range (M + 1), B t = ∑ t ∈ Icc (K + 1) M, (1 / (Real.pi * (t : ℝ))) ^ 2 := by
    rw [hB, ← sum_filter]
    congr 1
    ext t
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  have hpi : 0 < Real.pi := Real.pi_pos
  have h3 : ∑ t ∈ Icc (K + 1) M, (1 / (Real.pi * (t : ℝ))) ^ 2
      = 1 / Real.pi ^ 2 * ∑ t ∈ Icc (K + 1) M, 1 / (t : ℝ) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [div_pow, mul_pow, one_pow, one_div_mul_one_div]
  have h4 := sum_inv_sq_lt K M
  calc ∑ β, ‖ft (fun y => rhoC y - PK n K y) β‖ ^ 2
      ≤ ∑ t ∈ range (M + 1), (‖ft (fun y => rhoC y - PK n K y) ((t : ℤ) : ZMod n)‖ ^ 2
          + ‖ft (fun y => rhoC y - PK n K y) (-((t : ℤ) : ZMod n))‖ ^ 2) :=
        sum_le_sum_pm hodd (fun β => ‖ft (fun y => rhoC y - PK n K y) β‖ ^ 2)
          (fun _ => sq_nonneg _)
    _ ≤ ∑ t ∈ range (M + 1), 2 * B t := sum_le_sum hstep
    _ = 2 * (1 / Real.pi ^ 2 * ∑ t ∈ Icc (K + 1) M, 1 / (t : ℝ) ^ 2) := by
        rw [← mul_sum, hsum, h3]
    _ < 2 * (1 / Real.pi ^ 2 * (1 / ((K : ℝ) + 1 / 2))) := by gcongr
    _ = 2 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) := by
        field_simp

lemma UK_eq (lam : ZMod n) (K : ℕ) (x : ZMod n) :
    UK lam K x = PK n K x + PK n K (lam * x) + PK n K (lam ^ 2 * x) := by
  unfold UK PK gIndex
  rw [sum_product, sum_range_succ, sum_range_succ, sum_range_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    refine sum_congr rfl fun m _ => ?_ <;> congr 2 <;> ring

end Approx

section Main

variable {n : ℕ} [NeZero n] [Fact n.Prime]

lemma g0_sub_UK (lam : ZMod n) (hlam : lam ^ 2 + lam + 1 = 0) (K : ℕ) (x : ZMod n) :
    (g0 lam x : ℂ) - UK lam K x
      = (rhoC x - PK n K x) + (rhoC (lam * x) - PK n K (lam * x))
        + (rhoC (lam ^ 2 * x) - PK n K (lam ^ 2 * x)) := by
  rw [gSawtooth n lam hlam x, UK_eq]
  ring

omit [NeZero n] [Fact n.Prime] in
lemma norm_add3_sq_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h0 : 0 ≤ ‖a + b + c‖ := norm_nonneg _
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

lemma DG_le (lam : ZMod n) (hlam : lam ^ 2 + lam + 1 = 0) (K : ℕ) :
    DG lam K ≤ 9 * ∑ β, ‖ft (fun y => rhoC y - PK n K y) β‖ ^ 2 := by
  set h : ZMod n → ℂ := fun y => rhoC y - PK n K y with hh
  have hl := ProofsF1.lam_ne_zero hlam
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hpt : ∀ x, ‖(g0 lam x : ℂ) - UK lam K x‖ ^ 2
      ≤ 3 * (‖h x‖ ^ 2 + ‖h (lam * x)‖ ^ 2 + ‖h (lam ^ 2 * x)‖ ^ 2) := by
    intro x
    rw [g0_sub_UK lam hlam K x]
    exact norm_add3_sq_le _ _ _
  have e1 : ∑ x, ‖h (lam * x)‖ ^ 2 = ∑ x, ‖h x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft₀ lam hl) (fun x => ‖h x‖ ^ 2)
  have e2 : ∑ x, ‖h (lam ^ 2 * x)‖ ^ 2 = ∑ x, ‖h x‖ ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft₀ (lam ^ 2) hl2) (fun x => ‖h x‖ ^ 2)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [parseval h]
  unfold DG
  calc 1 / (n : ℝ) * ∑ x, ‖(g0 lam x : ℂ) - UK lam K x‖ ^ 2
      ≤ 1 / (n : ℝ) * ∑ x, 3 * (‖h x‖ ^ 2 + ‖h (lam * x)‖ ^ 2 + ‖h (lam ^ 2 * x)‖ ^ 2) := by
        gcongr with x
        exact hpt x
    _ = 1 / (n : ℝ) * (3 * (∑ x, ‖h x‖ ^ 2 + ∑ x, ‖h (lam * x)‖ ^ 2
          + ∑ x, ‖h (lam ^ 2 * x)‖ ^ 2)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ = 9 * (1 / (n : ℝ) * ∑ k, ‖h k‖ ^ 2) := by
        rw [e1, e2]
        ring

end Main

theorem gApprox : KeyaiFormal.GApprox := by
  intro n _ _ lam hlam K _ hK
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (n_ne_two hlam)
  calc DG lam K ≤ 9 * ∑ β, ‖ft (fun y => rhoC y - PK n K y) β‖ ^ 2 := DG_le lam hlam K
    _ < 9 * (2 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2))) :=
        mul_lt_mul_of_pos_left (tail_rho_lt hodd K hK) (by norm_num)
    _ = 18 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) := by ring

section Star

variable {n : ℕ}

lemma mem_gIndex {K : ℕ} {p : ℕ × ℤ} :
    p ∈ gIndex K ↔ p.1 < 3 ∧ p.2 ≠ 0 ∧ -(K : ℤ) ≤ p.2 ∧ p.2 ≤ K := by
  rw [gIndex, mem_product, mem_range, mem_W]

lemma card_gIndex (K : ℕ) : (gIndex K).card = 6 * K := by
  have hw : (window K).card = 2 * K + 1 := by
    unfold window
    rw [Int.card_Icc]
    omega
  have h0 : (0 : ℤ) ∈ window K := by
    unfold window
    rw [mem_Icc]
    omega
  unfold gIndex
  rw [card_product, card_range, card_erase_of_mem h0, hw]
  omega

lemma mem_GammaG_of (lam : ZMod n) {K : ℕ} {p : ℕ × ℤ} (hp : p ∈ gIndex K) :
    lam ^ p.1 * (p.2 : ZMod n) ∈ GammaG lam K :=
  mem_image_of_mem (fun p : ℕ × ℤ => lam ^ p.1 * (p.2 : ZMod n)) hp

lemma neg_mem_GammaG (lam : ZMod n) {K : ℕ} {α : ZMod n} (hα : α ∈ GammaG lam K) :
    -α ∈ GammaG lam K := by
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := mem_image.1 hα
  obtain ⟨hj, hm0, hm1, hm2⟩ := mem_gIndex.1 hp
  have hp' : (j, -m) ∈ gIndex K := mem_gIndex.2 ⟨hj, neg_ne_zero.2 hm0, by simp only; omega,
    by simp only; omega⟩
  have h := mem_GammaG_of lam hp'
  simp only [Int.cast_neg, mul_neg] at h
  exact h

lemma GammaG_ne_zero [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ}
    (hK : 2 * K + 1 ≤ n) {α : ZMod n} (hα : α ∈ GammaG lam K) : α ≠ 0 := by
  obtain ⟨⟨j, m⟩, hp, rfl⟩ := mem_image.1 hα
  obtain ⟨_, hm0, hm1, hm2⟩ := mem_gIndex.1 hp
  intro h
  have hm : (m : ZMod n) = 0 :=
    (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (ProofsF1.lam_ne_zero hlam))
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hm
  have := Int.eq_zero_of_abs_lt_dvd hm (by rw [abs_lt]; constructor <;> omega)
  exact hm0 this

theorem zeroNotInGammaG : KeyaiFormal.ZeroNotInGammaG := by
  intro n _ lam hlam K hK h0
  exact GammaG_ne_zero hlam hK h0 rfl

lemma nl_one [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} {m m' : ℤ}
    (hm0 : m ≠ 0) (hm1 : -(K : ℤ) ≤ m) (hm2 : m ≤ K) (hm'1 : -(K : ℤ) ≤ m') (hm'2 : m' ≤ K)
    (h : (m : ZMod n) = lam * m') : (n : ℤ) ≤ 3 * (K : ℤ) ^ 2 := by
  have hne : (m, -m') ≠ ((0 : ℤ), (0 : ℤ)) := by
    intro he
    exact hm0 (Prod.mk.inj he).1
  have hN := ProofsC44d.normLemma n lam hlam m (-m') hne (by push_cast; rw [h]; ring)
  nlinarith [mul_nonneg (sub_nonneg.2 hm2) (neg_le_iff_add_nonneg.1 hm'1),
    mul_nonneg (neg_le_iff_add_nonneg.1 hm1) (sub_nonneg.2 hm'2),
    mul_nonneg (sub_nonneg.2 hm2) (neg_le_iff_add_nonneg.1 hm1),
    mul_nonneg (sub_nonneg.2 hm'2) (neg_le_iff_add_nonneg.1 hm'1)]

lemma nl_two [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) {K : ℕ} {m m' : ℤ}
    (hm0 : m ≠ 0) (hm1 : -(K : ℤ) ≤ m) (hm2 : m ≤ K) (hm'1 : -(K : ℤ) ≤ m') (hm'2 : m' ≤ K)
    (h : (m : ZMod n) = lam ^ 2 * m') : (n : ℤ) ≤ 3 * (K : ℤ) ^ 2 := by
  have hne : (m + m', m') ≠ ((0 : ℤ), (0 : ℤ)) := by
    intro he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact hm0 (by omega)
  have hN := ProofsC44d.normLemma n lam hlam (m + m') m' hne
    (by push_cast; linear_combination h + (m' : ZMod n) * hlam)
  nlinarith [mul_nonneg (sub_nonneg.2 hm2) (neg_le_iff_add_nonneg.1 hm'1),
    mul_nonneg (neg_le_iff_add_nonneg.1 hm1) (sub_nonneg.2 hm'2),
    mul_nonneg (sub_nonneg.2 hm2) (neg_le_iff_add_nonneg.1 hm1),
    mul_nonneg (sub_nonneg.2 hm'2) (neg_le_iff_add_nonneg.1 hm'1)]

theorem gammaGCard : KeyaiFormal.GammaGCard := by
  intro n _ lam hlam K
  refine ⟨?_, fun hK => ?_⟩
  · unfold GammaG
    rw [← card_gIndex K]
    exact card_image_le
  · unfold GammaG
    rw [← card_gIndex K]
    apply card_image_of_injOn
    rintro ⟨j, m⟩ hp ⟨j', m'⟩ hp' he
    obtain ⟨hj, hm0, hm1, hm2⟩ := mem_gIndex.1 hp
    obtain ⟨hj', hm'0, hm'1, hm'2⟩ := mem_gIndex.1 hp'
    simp only at hj hm0 hm1 hm2 hj' hm'0 hm'1 hm'2 he
    have hl := ProofsF1.lam_ne_zero hlam
    have hK3 : ¬ (n : ℤ) ≤ 3 * (K : ℤ) ^ 2 := by
      apply not_le.2
      exact_mod_cast hK
    have hK1 : 1 ≤ K := by omega
    have h2K : 2 * K < n := by nlinarith
    have hinj : (m : ZMod n) = m' → m = m' := fun h =>
      (intCast_eq_iff_of_abs_lt m m' (by rw [abs_lt]; constructor <;> omega)).1 h
    interval_cases j <;> interval_cases j' <;> try simp only [pow_zero, pow_one, one_mul] at he
    · rw [hinj he]
    · exact absurd (nl_one hlam hm0 hm1 hm2 hm'1 hm'2 he) hK3
    · exact absurd (nl_two hlam hm0 hm1 hm2 hm'1 hm'2 he) hK3
    · exact absurd (nl_one hlam hm'0 hm'1 hm'2 hm1 hm2 he.symm) hK3
    · rw [hinj (mul_left_cancel₀ hl he)]
    · have h : (m : ZMod n) = lam * m' := mul_left_cancel₀ hl (by rw [he]; ring)
      exact absurd (nl_one hlam hm0 hm1 hm2 hm'1 hm'2 h) hK3
    · exact absurd (nl_two hlam hm'0 hm'1 hm'2 hm1 hm2 he.symm) hK3
    · have h : (m' : ZMod n) = lam * m := mul_left_cancel₀ hl (by rw [← he]; ring)
      exact absurd (nl_one hlam hm'0 hm'1 hm'2 hm1 hm2 h) hK3
    · rw [hinj (mul_left_cancel₀ (pow_ne_zero 2 hl) he)]

end Star

lemma sum_W_le (K : ℕ) (F : ℤ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    ∑ m ∈ (window K).erase 0, F m
      ≤ ∑ t ∈ range K, (F ((t + 1 : ℕ) : ℤ) + F (-((t + 1 : ℕ) : ℤ))) := by
  set U1 := (range K).image (fun t : ℕ => ((t + 1 : ℕ) : ℤ)) with hU1
  set U2 := (range K).image (fun t : ℕ => -((t + 1 : ℕ) : ℤ)) with hU2
  have hsub : (window K).erase 0 ⊆ U1 ∪ U2 := by
    intro m hm
    obtain ⟨hm0, hm1, hm2⟩ := mem_W.1 hm
    rcases lt_or_gt_of_ne hm0 with h | h
    · refine mem_union_right _ (mem_image.2 ⟨(-m - 1).toNat, mem_range.2 (by omega), ?_⟩)
      push_cast
      omega
    · refine mem_union_left _ (mem_image.2 ⟨(m - 1).toNat, mem_range.2 (by omega), ?_⟩)
      push_cast
      omega
  calc ∑ m ∈ (window K).erase 0, F m ≤ ∑ m ∈ U1 ∪ U2, F m :=
        sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hF m)
    _ ≤ ∑ m ∈ U1, F m + ∑ m ∈ U2, F m := by
        have h := sum_union_inter (s₁ := U1) (s₂ := U2) (f := F)
        have h' : 0 ≤ ∑ m ∈ U1 ∩ U2, F m := sum_nonneg fun m _ => hF m
        linarith
    _ ≤ ∑ t ∈ range K, F ((t + 1 : ℕ) : ℤ) + ∑ t ∈ range K, F (-((t + 1 : ℕ) : ℤ)) :=
        add_le_add (sum_image_le_of_nonneg fun _ _ => hF _)
          (sum_image_le_of_nonneg fun _ _ => hF _)
    _ = _ := by rw [← sum_add_distrib]

lemma harmonic_real (K : ℕ) : (harmonic K : ℝ) = ∑ i ∈ range K, 1 / ((i : ℝ) + 1) := by
  unfold harmonic
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [one_div]

lemma sum_W_rhoHat_le {n : ℕ} [NeZero n] (K : ℕ) (hK : 2 * K + 1 ≤ n) :
    ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖
      ≤ 2 / Real.pi * (harmonic K : ℝ) := by
  refine (sum_W_le K (fun m => ‖ft (rhoC (n := n)) (m : ZMod n)‖) fun _ => norm_nonneg _).trans ?_
  rw [harmonic_real, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < K := mem_range.1 hi
  have hb := norm_rhoHat_le (n := n) (i + 1) (by omega) (by omega)
  rw [Int.cast_neg, norm_rhoHat_neg]
  have e : 2 / Real.pi * (1 / ((i : ℝ) + 1)) = 2 * (1 / (Real.pi * ((i + 1 : ℕ) : ℝ))) := by
    push_cast
    field_simp
  rw [e]
  linarith

lemma LambdaG_eq {n : ℕ} [NeZero n] (K : ℕ) :
    LambdaG n K = 3 * ∑ m ∈ (window K).erase 0, ‖ft (rhoC (n := n)) (m : ZMod n)‖ := by
  unfold LambdaG gIndex
  simp only [sum_product, sum_const, card_range, nsmul_eq_mul]
  norm_num

theorem lambdaGBound : KeyaiFormal.LambdaGBound := by
  intro n _ K hK
  rw [LambdaG_eq]
  have h := sum_W_rhoHat_le (n := n) K hK
  have e : 6 / Real.pi * (harmonic K : ℝ) = 3 * (2 / Real.pi * (harmonic K : ℝ)) := by ring
  rw [e]
  linarith

section L1

variable {n : ℕ} [NeZero n]

lemma ft_add (a b : ZMod n → ℂ) (γ : ZMod n) :
    ft (fun k => a k + b k) γ = ft a γ + ft b γ := by
  simp only [ft_eq, add_mul, sum_add_distrib, mul_add]

lemma ft_comp_mul [Fact n.Prime] (f : ZMod n → ℂ) (c : ZMod n) (hc : c ≠ 0) (γ : ZMod n) :
    ft (fun k => f (c * k)) γ = ft f (c⁻¹ * γ) := by
  rw [ft_eq, ft_eq]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ c hc) (fun y => f y * 𝐞 (-(c⁻¹ * γ * y)))]
  refine sum_congr rfl fun k _ => ?_
  show f (c * k) * 𝐞 (-(γ * k)) = f (c * k) * 𝐞 (-(c⁻¹ * γ * (c * k)))
  have e : c⁻¹ * γ * (c * k) = γ * k := by
    calc c⁻¹ * γ * (c * k) = (c⁻¹ * c) * (γ * k) := by ring
      _ = γ * k := by rw [inv_mul_cancel₀ hc, one_mul]
  rw [e]

lemma l1_comp_mul [Fact n.Prime] (f : ZMod n → ℂ) (c : ZMod n) (hc : c ≠ 0) :
    ∑ γ, ‖ft (fun k => f (c * k)) γ‖ = ∑ γ, ‖ft f γ‖ := by
  simp_rw [ft_comp_mul f c hc]
  exact Equiv.sum_comp (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc)) (fun γ => ‖ft f γ‖)

omit [NeZero n] in

lemma gC_eq (lam : ZMod n) (k : ZMod n) :
    (g lam k : ℂ) = (g0 lam k : ℂ) + if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [g0, g, J, sgn]
  · simp [g0, hk]

lemma ft_delta (γ : ZMod n) : ft (fun k => if k = 0 then (1 : ℂ) else 0) γ = 1 / (n : ℂ) := by
  rw [ft_eq]
  simp

lemma ft_g_eq (lam : ZMod n) (γ : ZMod n) :
    ft (fun k => (g lam k : ℂ)) γ = ft (fun k => (g0 lam k : ℂ)) γ + 1 / (n : ℂ) := by
  simp_rw [gC_eq]
  rw [ft_add, ft_delta]

lemma l1_g0_le [Fact n.Prime] (lam : ZMod n) (hlam : lam ^ 2 + lam + 1 = 0) :
    ∑ γ, ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ≤ 3 * ∑ γ, ‖ft (rhoC (n := n)) γ‖ := by
  have hl := ProofsF1.lam_ne_zero hlam
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hf : (fun k => (g0 lam k : ℂ))
      = fun k => rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k) := by
    funext k
    exact gSawtooth n lam hlam k
  rw [hf]
  have hpt : ∀ γ, ‖ft (fun k => rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k)) γ‖
      ≤ ‖ft (rhoC (n := n)) γ‖ + ‖ft (fun k => rhoC (lam * k)) γ‖
        + ‖ft (fun k => rhoC (lam ^ 2 * k)) γ‖ := by
    intro γ
    rw [ft_add (fun k => rhoC k + rhoC (lam * k)), ft_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ∑ γ, ‖ft (fun k => rhoC k + rhoC (lam * k) + rhoC (lam ^ 2 * k)) γ‖
      ≤ ∑ γ, (‖ft (rhoC (n := n)) γ‖ + ‖ft (fun k => rhoC (lam * k)) γ‖
          + ‖ft (fun k => rhoC (lam ^ 2 * k)) γ‖) := sum_le_sum fun γ _ => hpt γ
    _ = ∑ γ, ‖ft (rhoC (n := n)) γ‖ + ∑ γ, ‖ft (fun k => rhoC (lam * k)) γ‖
          + ∑ γ, ‖ft (fun k => rhoC (lam ^ 2 * k)) γ‖ := by
        rw [sum_add_distrib, sum_add_distrib]
    _ = 3 * ∑ γ, ‖ft (rhoC (n := n)) γ‖ := by
        rw [l1_comp_mul rhoC lam hl, l1_comp_mul rhoC (lam ^ 2) hl2]
        ring

lemma l1_g_le (lam : ZMod n) :
    ∑ γ, ‖ft (fun k => (g lam k : ℂ)) γ‖ ≤ ∑ γ, ‖ft (fun k => (g0 lam k : ℂ)) γ‖ + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  calc ∑ γ, ‖ft (fun k => (g lam k : ℂ)) γ‖
      ≤ ∑ γ, (‖ft (fun k => (g0 lam k : ℂ)) γ‖ + 1 / (n : ℝ)) := by
        refine sum_le_sum fun γ _ => ?_
        rw [ft_g_eq, ← hd]
        exact norm_add_le _ _
    _ = ∑ γ, ‖ft (fun k => (g0 lam k : ℂ)) γ‖ + 1 := by
        rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

end L1

theorem l1G0Sharp : KeyaiFormal.L1G0Sharp := by
  intro n _ _ lam hlam
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (n_ne_two hlam)
  have h1 := l1_g0_le lam hlam
  have h2 := l1_rho_le (n := n) hodd
  have h3 : ∑ γ, ‖ft (fun k => (g0 lam k : ℂ)) γ‖
      ≤ 6 / Real.pi * (harmonic ((n - 1) / 2) : ℝ) := by
    have e : 6 / Real.pi * (harmonic ((n - 1) / 2) : ℝ)
        = 3 * (2 / Real.pi * (harmonic ((n - 1) / 2) : ℝ)) := by ring
    rw [e]
    linarith
  exact ⟨h3, (l1_g_le lam).trans (by linarith)⟩

section Conc

variable {n : ℕ} [NeZero n]

lemma ft_UK (lam : ZMod n) (K : ℕ) (γ : ZMod n) :
    ft (UK lam K) γ = ∑ p ∈ gIndex K, ft (rhoC (n := n)) (p.2 : ZMod n)
      * (if lam ^ p.1 * (p.2 : ZMod n) = γ then 1 else 0) := by
  have e : UK lam K = fun x => ∑ p ∈ gIndex K, ft (rhoC (n := n)) (p.2 : ZMod n)
      * 𝐞 ((fun p : ℕ × ℤ => lam ^ p.1 * (p.2 : ZMod n)) p * x) := rfl
  rw [e, ft_trig]

lemma ft_UK_eq_zero (lam : ZMod n) (K : ℕ) (γ : ZMod n) (hγ : γ ∉ GammaG lam K) :
    ft (UK lam K) γ = 0 := by
  rw [ft_UK]
  refine sum_eq_zero fun p hp => ?_
  rw [if_neg, mul_zero]
  intro h
  exact hγ (h ▸ mem_GammaG_of lam hp)

lemma norm_ft_UK_le (lam : ZMod n) (K : ℕ) (γ : ZMod n) : ‖ft (UK lam K) γ‖ ≤ LambdaG n K := by
  rw [ft_UK]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  split_ifs <;> simp

lemma norm_UK_le (lam : ZMod n) (K : ℕ) (x : ZMod n) : ‖UK lam K x‖ ≤ LambdaG n K := by
  unfold UK LambdaG
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul, norm_e, mul_one]

lemma tail0_le_DG (lam : ZMod n) (K : ℕ) :
    ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 ≤ DG lam K := by
  unfold DG
  rw [← parseval (fun x => (g0 lam x : ℂ) - UK lam K x)]
  calc ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2
      = ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun x => (g0 lam x : ℂ) - UK lam K x) γ‖ ^ 2 := by
        refine sum_congr rfl fun γ hγ => ?_
        rw [ft_sub, ft_UK_eq_zero lam K γ (mem_sdiff.1 hγ).2, sub_zero]
    _ ≤ ∑ γ, ‖ft (fun x => (g0 lam x : ℂ) - UK lam K x) γ‖ ^ 2 :=
        sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

omit [NeZero n] in

lemma g0_neg [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) (k : ZMod n) :
    g0 lam (-k) = - g0 lam k := by
  by_cases hk : k = 0
  · subst hk
    simp [g0]
  · have hk' : -k ≠ 0 := neg_ne_zero.2 hk
    simp only [g0, if_neg hk, if_neg hk']
    exact ProofsF1.gOdd n (n_ne_two hlam) lam hlam k hk

lemma re_ft_g0 [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) (γ : ZMod n) :
    (ft (fun k => (g0 lam k : ℂ)) γ).re = 0 := by
  refine re_ft_eq_zero_of_odd _ (fun k => ?_) (fun k => ?_) γ
  · exact map_intCast _ _
  · rw [g0_neg hlam k]
    push_cast
    ring

lemma norm_ft_g_sq [Fact n.Prime] {lam : ZMod n} (hlam : lam ^ 2 + lam + 1 = 0) (γ : ZMod n) :
    ‖ft (fun k => (g lam k : ℂ)) γ‖ ^ 2
      = ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 + (1 / (n : ℝ)) ^ 2 := by
  rw [ft_g_eq]
  set a := ft (fun k => (g0 lam k : ℂ)) γ
  have ha : a.re = 0 := re_ft_g0 hlam γ
  have e : (1 / (n : ℂ)) = ((1 / (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, ha]
  ring

end Conc

theorem gConcentration : KeyaiFormal.GConcentration := by
  intro n _ _ lam hlam K hK1 hK
  have hD := gApprox n lam hlam K hK1 hK
  have hT0 := tail0_le_DG lam K
  refine ⟨lt_of_le_of_lt hT0 hD, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hcard : ((univ \ GammaG lam K).card : ℝ) ≤ n := by
    have h := card_le_univ (univ \ GammaG lam K)
    rw [ZMod.card] at h
    exact_mod_cast h
  calc ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g lam k : ℂ)) γ‖ ^ 2
      = ∑ γ ∈ (univ \ GammaG lam K),
          (‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 + (1 / (n : ℝ)) ^ 2) :=
        sum_congr rfl fun γ _ => norm_ft_g_sq hlam γ
    _ = ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2
          + ((univ \ GammaG lam K).card : ℝ) * (1 / (n : ℝ)) ^ 2 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2
          + (n : ℝ) * (1 / (n : ℝ)) ^ 2 := by gcongr
    _ = ∑ γ ∈ (univ \ GammaG lam K), ‖ft (fun k => (g0 lam k : ℂ)) γ‖ ^ 2 + 1 / (n : ℝ) := by
        field_simp
    _ < 18 / (Real.pi ^ 2 * ((K : ℝ) + 1 / 2)) + 1 / (n : ℝ) := by linarith

end KeyaiFormal.ProofsC44G1
