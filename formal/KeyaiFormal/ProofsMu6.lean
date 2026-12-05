import Mathlib
import KeyaiFormal.StatementsMu6

/-! Lower bounds for an abstract group model with equality up to roots of unity. -/

namespace KeyaiFormal.ProofsMu6

open KeyaiFormal Finset

section Forms

variable {n : ℕ}

lemma eval_scale (u : ZMod n) (f : GForm n) (x : ZMod n) :
    (GForm.scale u f).eval x = u * f.eval x := by
  simp only [GForm.eval, GForm.scale]; ring

lemma scale_scale (u v : ZMod n) (f : GForm n) :
    GForm.scale u (GForm.scale v f) = GForm.scale (u * v) f := by
  ext <;> simp only [GForm.scale] <;> ring

lemma scale_one (f : GForm n) : GForm.scale 1 f = f := by
  ext <;> simp [GForm.scale]

end Forms

section Count

lemma card_lt_pairs (m : ℕ) :
    (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card = m.choose 2 := by
  have hswap : (univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card =
      (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa using hp
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
  have hsplit : (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).card +
      (univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card = m * m - m := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)) ∪
          (univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) =
            (univ : Finset (Fin m)).offDiag := by
        ext p
        simp only [mem_union, mem_filter, mem_univ, true_and, mem_offDiag]
        exact lt_or_lt_iff_ne
      rw [hu, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact absurd (h1.trans h2) (lt_irrefl _)
  rw [Nat.choose_two_right]
  have hmm : m * m - m = m * (m - 1) := by rw [Nat.mul_sub_one]
  rw [hmm, hswap] at hsplit
  generalize m * (m - 1) = t at hsplit ⊢
  omega

variable {n : ℕ} [NeZero n] [Fact n.Prime]

lemma card_agree_le_one (f g : GForm n)
    {d : DecidablePred fun x : ZMod n => f.eval x = g.eval x ∧ f ≠ g} :
    (univ.filter (fun x : ZMod n => f.eval x = g.eval x ∧ f ≠ g)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_univ, true_and, GForm.eval] at hx hy
  obtain ⟨hx, hfg⟩ := hx
  obtain ⟨hy, -⟩ := hy
  by_contra hxy
  apply hfg
  have h1 : (f.b - g.b) * (x - y) = 0 := by linear_combination hx - hy
  rcases mul_eq_zero.1 h1 with h2 | h2
  · ext
    · linear_combination hx - x * h2
    · exact sub_eq_zero.1 h2
  · exact absurd (sub_eq_zero.1 h2) hxy

open Classical in

theorem wBadSet_card (W : Subgroup (ZMod n)ˣ) {m : ℕ} (F : Fin m → GForm n) :
    (wBadSet W F).card ≤ Nat.card W * m.choose 2 + m := by
  set P := univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  set Wf := univ.filter (fun w : (ZMod n)ˣ => w ∈ W)
  set R : (Fin m × Fin m) × (ZMod n)ˣ → Finset (ZMod n) := fun t =>
    univ.filter (fun x => (F t.1.1).eval x = (GForm.scale (t.2 : ZMod n) (F t.1.2)).eval x ∧
      F t.1.1 ≠ GForm.scale (t.2 : ZMod n) (F t.1.2))
  set Z : Fin m → Finset (ZMod n) := fun i =>
    univ.filter (fun x => (F i).eval x = (⟨0, 0⟩ : GForm n).eval x ∧ F i ≠ ⟨0, 0⟩)
  have hsub : wBadSet W F ⊆ (P ×ˢ Wf).biUnion R ∪ univ.biUnion Z := by
    intro x hx
    simp only [wBadSet, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, j, w, hw, hxe, hne⟩ := hx
    rcases lt_trichotomy i j with hij | rfl | hji
    · apply mem_union_left
      rw [mem_biUnion]
      refine ⟨((i, j), w), ?_, ?_⟩
      · exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hij⟩, mem_filter.2 ⟨mem_univ _, hw⟩⟩
      · simp only [R, mem_filter, mem_univ, true_and]
        exact ⟨by rw [eval_scale]; exact hxe, hne⟩
    · apply mem_union_right
      rw [mem_biUnion]
      refine ⟨i, mem_univ _, ?_⟩
      simp only [Z, mem_filter, mem_univ, true_and]
      have hw1 : (w : ZMod n) ≠ 1 := by
        intro h1; apply hne; rw [h1, scale_one]
      have h0 : F i ≠ ⟨0, 0⟩ := by
        intro h0; apply hne; rw [h0]; ext <;> simp [GForm.scale]
      refine ⟨?_, h0⟩
      have hz : (1 - (w : ZMod n)) * (F i).eval x = 0 := by linear_combination hxe
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd (sub_eq_zero.1 h).symm hw1
      · rw [h]; simp [GForm.eval]
    · apply mem_union_left
      rw [mem_biUnion]
      refine ⟨((j, i), w⁻¹), ?_, ?_⟩
      · exact mem_product.2
          ⟨mem_filter.2 ⟨mem_univ _, hji⟩, mem_filter.2 ⟨mem_univ _, W.inv_mem hw⟩⟩
      · simp only [R, mem_filter, mem_univ, true_and]
        have hinv : ((w⁻¹ : (ZMod n)ˣ) : ZMod n) * (w : ZMod n) = 1 := Units.inv_mul w
        refine ⟨?_, ?_⟩
        · rw [eval_scale, hxe, ← mul_assoc, hinv, one_mul]
        · intro h; apply hne
          rw [h, scale_scale]
          have hinv' : (w : ZMod n) * ((w⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := Units.mul_inv w
          rw [hinv', scale_one]
  have hP : P.card = m.choose 2 := card_lt_pairs m
  have hWf : Wf.card = Nat.card W := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype Wf (by simp [Wf])).symm
  calc (wBadSet W F).card ≤ ((P ×ˢ Wf).biUnion R ∪ univ.biUnion Z).card := card_le_card hsub
    _ ≤ ((P ×ˢ Wf).biUnion R).card + (univ.biUnion Z).card := card_union_le _ _
    _ ≤ (∑ t ∈ P ×ˢ Wf, (R t).card) + ∑ i, (Z i).card :=
        add_le_add card_biUnion_le card_biUnion_le
    _ ≤ (∑ _t ∈ P ×ˢ Wf, 1) + ∑ _i : Fin m, 1 := by
        gcongr with t _ i _
        · exact card_agree_le_one _ _
        · exact card_agree_le_one _ _
    _ = Nat.card W * m.choose 2 + m := by
        simp only [sum_const, smul_eq_mul, mul_one, card_product, card_univ, Fintype.card_fin]
        rw [hP, hWf, mul_comm]

end Count

section Generic

variable {n : ℕ} {α : Type}

def fView (W : Subgroup (ZMod n)ˣ) (L : List (GForm n)) : Set (ℕ × ℕ × (ZMod n)ˣ) :=
  {r | ∃ f g : GForm n, L[r.1]? = some f ∧ L[r.2.1]? = some g ∧ r.2.2 ∈ W ∧
    f = GForm.scale (r.2.2 : ZMod n) g}

def fHeld (A : WGenericAlg n α) (W : Subgroup (ZMod n)ˣ) : ℕ → List (GForm n)
  | 0 => [GForm.gen n, GForm.chal n]
  | k + 1 => fHeld A W k ++ [A.next (fView W (fHeld A W k))]

lemma fHeld_length (A : WGenericAlg n α) (W : Subgroup (ZMod n)ˣ) (k : ℕ) :
    (fHeld A W k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fHeld, ih]

lemma fHeld_prefix (A : WGenericAlg n α) (W : Subgroup (ZMod n)ˣ) {k q : ℕ} (hkq : k ≤ q)
    {i : ℕ} {f : GForm n} (h : (fHeld A W k)[i]? = some f) : (fHeld A W q)[i]? = some f := by
  induction q, hkq using Nat.le_induction with
  | base => exact h
  | succ q hkq ih =>
    have hi : i < (fHeld A W q).length := (List.getElem?_eq_some_iff.1 ih).1
    simp only [fHeld]
    rw [List.getElem?_append_left hi]
    exact ih

lemma wView_eq_fView (W : Subgroup (ZMod n)ˣ) (L : List (GForm n)) (x : ZMod n)
    (hL : ∀ (i j : ℕ) (f g : GForm n) (w : (ZMod n)ˣ), L[i]? = some f → L[j]? = some g →
      w ∈ W → f.eval x = (w : ZMod n) * g.eval x → f = GForm.scale (w : ZMod n) g) :
    wView W L x = fView W L := by
  ext ⟨i, j, w⟩
  simp only [wView, fView, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, g, hf, hg, hw, he⟩
    exact ⟨f, g, hf, hg, hw, hL i j f g w hf hg hw he⟩
  · rintro ⟨f, g, hf, hg, hw, he⟩
    exact ⟨f, g, hf, hg, hw, by rw [he, eval_scale]⟩

open Classical in

lemma generic_constant (n : ℕ) [NeZero n] [Fact n.Prime] (W : Subgroup (ZMod n)ˣ) (α : Type)
    (A : WGenericAlg n α) (q : ℕ) :
    ∃ (c : α) (B : Finset (ZMod n)), B.card ≤ Nat.card W * (q + 2).choose 2 + (q + 2) ∧
      ∀ x : ZMod n, x ∉ B → A.run W q x = c := by
  let F : Fin (q + 2) → GForm n := fun i => (fHeld A W q).getD i.val ⟨0, 0⟩
  refine ⟨A.out (fView W (fHeld A W q)), wBadSet W F, wBadSet_card W F, ?_⟩
  intro x hx
  have hgood : ∀ k, k ≤ q → ∀ (i j : ℕ) (f g : GForm n) (w : (ZMod n)ˣ),
      (fHeld A W k)[i]? = some f → (fHeld A W k)[j]? = some g → w ∈ W →
      f.eval x = (w : ZMod n) * g.eval x → f = GForm.scale (w : ZMod n) g := by
    intro k hk i j f g w hf hg hw he
    have hf' := fHeld_prefix A W hk hf
    have hg' := fHeld_prefix A W hk hg
    have hi : i < q + 2 := by
      rw [← fHeld_length A W q]; exact (List.getElem?_eq_some_iff.1 hf').1
    have hj : j < q + 2 := by
      rw [← fHeld_length A W q]; exact (List.getElem?_eq_some_iff.1 hg').1
    have hFi : F ⟨i, hi⟩ = f := by
      simp only [F, List.getD_eq_getElem?_getD, hf', Option.getD_some]
    have hFj : F ⟨j, hj⟩ = g := by
      simp only [F, List.getD_eq_getElem?_getD, hg', Option.getD_some]
    by_contra hne
    apply hx
    simp only [wBadSet, mem_filter, mem_univ, true_and]
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, w, hw, by rw [hFi, hFj]; exact he, by rw [hFi, hFj]; exact hne⟩
  have hheld : ∀ k, k ≤ q → A.held W x k = fHeld A W k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have ih' := ih (by omega)
      simp only [WGenericAlg.held, fHeld, ih']
      rw [wView_eq_fView W _ x (hgood k (by omega))]
  simp only [WGenericAlg.run, hheld q le_rfl]
  rw [wView_eq_fView W _ x (hgood q le_rfl)]

lemma agree_card_le (n : ℕ) [NeZero n] [Fact n.Prime] (W : Subgroup (ZMod n)ˣ) (α : Type)
    (A : WGenericAlg n α) (q : ℕ) (T : ZMod n → α) (M : ℕ)
    {d₁ : ∀ a : α, DecidablePred fun x : ZMod n => T x = a}
    {d₂ : DecidablePred fun x : ZMod n => A.run W q x = T x}
    (hT : ∀ a : α, (univ.filter (fun x : ZMod n => T x = a)).card ≤ M) :
    (univ.filter (fun x : ZMod n => A.run W q x = T x)).card ≤
      M + (Nat.card W * (q + 2).choose 2 + (q + 2)) := by
  obtain ⟨c, B, hB, hc⟩ := generic_constant n W α A q
  classical
  calc (univ.filter (fun x : ZMod n => A.run W q x = T x)).card
      ≤ (B ∪ univ.filter (fun x : ZMod n => T x = c)).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        by_cases hxB : x ∈ B
        · exact mem_union_left _ hxB
        · apply mem_union_right
          simp only [mem_filter, mem_univ, true_and]
          rw [← hx, hc x hxB]
    _ ≤ B.card + (univ.filter (fun x : ZMod n => T x = c)).card := card_union_le _ _
    _ ≤ (Nat.card W * (q + 2).choose 2 + (q + 2)) + M := by
        refine add_le_add hB ?_
        convert hT c using 2
    _ = M + (Nat.card W * (q + 2).choose 2 + (q + 2)) := add_comm _ _

end Generic

section Prob

variable {n : ℕ} [NeZero n]

lemma successCount_le (W : Subgroup (ZMod n)ˣ) {α Ω : Type} [Fintype Ω]
    (A : Ω → WGenericAlg n α) (q : ℕ) (T : ZMod n → α) (K : ℕ)
    (h : ∀ (ω : Ω) {_ : DecidablePred fun x : ZMod n => (A ω).run W q x = T x},
      (univ.filter (fun x : ZMod n => (A ω).run W q x = T x)).card ≤ K) :
    wSuccessCount W A q T ≤ Fintype.card Ω * K := by
  classical
  unfold wSuccessCount
  rw [card_filter, Fintype.sum_prod_type]
  calc ∑ ω, ∑ x : ZMod n, (if (A ω).run W q x = T x then 1 else 0)
      = ∑ ω, (univ.filter (fun x : ZMod n => (A ω).run W q x = T x)).card := by
        refine sum_congr rfl (fun ω _ => ?_)
        rw [card_filter]
    _ ≤ ∑ _ω : Ω, K := sum_le_sum (fun ω _ => h ω)
    _ = Fintype.card Ω * K := by simp

lemma successProb_le (W : Subgroup (ZMod n)ˣ) {α Ω : Type} [Fintype Ω]
    (A : Ω → WGenericAlg n α) (q : ℕ) (T : ZMod n → α) (X : ℕ)
    (h : wSuccessCount W A q T ≤ Fintype.card Ω * X) :
    wSuccessProb W A q T ≤ (X : ℝ) / (n : ℝ) := by
  unfold wSuccessProb
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul, div_zero]; positivity
  · have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hpos
    rw [div_le_div_iff₀ (by positivity) hn]
    have hc : (wSuccessCount W A q T : ℝ) ≤ Fintype.card Ω * X := by exact_mod_cast h
    calc (wSuccessCount W A q T : ℝ) * n ≤ (Fintype.card Ω * X) * n :=
          mul_le_mul_of_nonneg_right hc hn.le
      _ = X * (Fintype.card Ω * n) := by ring

end Prob

lemma mu6_card_le (n : ℕ) [Fact n.Prime] : Nat.card (mu6 n) ≤ 6 := by
  rw [Nat.card_eq_fintype_card]
  exact card_rootsOfUnity (ZMod n) 6

lemma two_mul_choose_two (q : ℕ) : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by
  have h := Nat.add_one_mul_choose_eq (q + 1) 1
  rw [Nat.choose_one_right] at h
  linarith

theorem wViewGroup : KeyaiFormal.WViewGroup := by
  intro A _ n _ G hG W L x
  have e1 : ∀ h : GForm n, h.elem G (x.val • G) = (h.a.val + h.b.val * x.val) • G := by
    intro h
    simp only [GForm.elem, smul_smul, add_smul]
  have key : ∀ (f g : GForm n) (w : (ZMod n)ˣ),
      f.elem G (x.val • G) = (w : ZMod n).val • g.elem G (x.val • G) ↔
        f.eval x = (w : ZMod n) * g.eval x := by
    intro f g w
    rw [e1, e1, smul_smul, nsmul_eq_nsmul_iff_modEq, hG, ← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val, GForm.eval]
  ext ⟨i, j, w⟩
  simp only [wGroupView, wView, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, g, hf, hg, hw, he⟩; exact ⟨f, g, hf, hg, hw, (key f g w).1 he⟩
  · rintro ⟨f, g, hf, hg, hw, he⟩; exact ⟨f, g, hf, hg, hw, (key f g w).2 he⟩

theorem wBadSetCard : KeyaiFormal.WBadSetCard := by
  intro n _ _ W m F
  exact wBadSet_card W F

theorem wGenericConstant : KeyaiFormal.WGenericConstant := by
  intro n _ _ W α A q
  exact generic_constant n W α A q

theorem wGenericAgreement : KeyaiFormal.WGenericAgreement := by
  intro n _ _ W α A q T M hT
  exact agree_card_le n W α A q T M hT

theorem mu6Card : KeyaiFormal.Mu6Card := by
  intro n _ h6
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod n)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have hn1 : n - 1 ≠ 0 := by
    have := (Fact.out : n.Prime).two_le; omega
  have hζ : orderOf (g ^ (orderOf g / 6)) = 6 :=
    orderOf_pow_orderOf_div (by rw [hg]; exact hn1) (by rw [hg]; exact h6)
  have hprim : IsPrimitiveRoot (g ^ (orderOf g / 6)) 6 := IsPrimitiveRoot.iff_orderOf.2 hζ
  rw [Nat.card_eq_fintype_card]
  exact hprim.card_rootsOfUnity'

theorem mu6Eq : KeyaiFormal.Mu6Eq := by
  intro n _ lam hlam u
  have h3 : lam ^ 3 = 1 := by linear_combination (lam - 1) * hlam
  rw [mem_rootsOfUnity']
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hu
    have hprod : ((u : ZMod n) - 1) * ((u : ZMod n) + 1) * ((u : ZMod n) - lam) *
        ((u : ZMod n) + lam) * ((u : ZMod n) - lam ^ 2) * ((u : ZMod n) + lam ^ 2) = 0 := by
      linear_combination hu - ((lam ^ 2 - lam + 1) * (u : ZMod n) ^ 4 -
        lam ^ 2 * (lam ^ 2 - lam + 1) * (u : ZMod n) ^ 2 + (lam - 1) * (lam ^ 3 + 1)) * hlam
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
    tauto
  · rintro (h | h | h | h | h | h) <;> rw [h]
    · ring
    · ring
    · linear_combination (lam ^ 3 + 1) * h3
    · linear_combination (lam ^ 3 + 1) * h3
    · linear_combination (lam ^ 9 + lam ^ 6 + lam ^ 3 + 1) * h3
    · linear_combination (lam ^ 9 + lam ^ 6 + lam ^ 3 + 1) * h3

theorem mu6PredicateProb : KeyaiFormal.Mu6PredicateProb := by
  intro n _ _ Ω _ A q T
  set t := (univ.filter (fun x : ZMod n => T x = true)).card with ht
  have htn : t ≤ n := by
    calc t ≤ (univ : Finset (ZMod n)).card := card_le_card (filter_subset _ _)
      _ = n := by rw [card_univ, ZMod.card]
  have hfalse : (univ.filter (fun x : ZMod n => T x = false)).card = n - t := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (ZMod n)))
      (fun x : ZMod n => T x = true)
    rw [card_univ, ZMod.card] at h
    have he : (univ.filter (fun x : ZMod n => ¬ T x = true)) =
        univ.filter (fun x : ZMod n => T x = false) := by
      ext x; simp
    rw [he] at h
    omega
  have hfib : ∀ a : Bool, (univ.filter (fun x : ZMod n => T x = a)).card ≤ max t (n - t) := by
    intro a
    cases a
    · rw [hfalse]; exact le_max_right _ _
    · exact le_max_left _ _
  set K := 6 * (q + 2).choose 2 + (q + 2) with hK
  have hcount : wSuccessCount (mu6 n) A q T ≤ Fintype.card Ω * (max t (n - t) + K) := by
    apply successCount_le
    intro ω _
    calc (univ.filter (fun x : ZMod n => (A ω).run (mu6 n) q x = T x)).card
        ≤ max t (n - t) + (Nat.card (mu6 n) * (q + 2).choose 2 + (q + 2)) :=
          agree_card_le n (mu6 n) Bool (A ω) q T (max t (n - t)) hfib
      _ ≤ max t (n - t) + K := by
          have := mu6_card_le n
          rw [hK]
          gcongr
  have hp := successProb_le (mu6 n) A q T _ hcount
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine hp.trans ?_
  rw [Nat.cast_add, add_div]
  gcongr
  rcases le_total (n - t) t with h | h
  · rw [max_eq_left h]
    exact le_max_left _ _
  · rw [max_eq_right h, Nat.cast_sub htn, sub_div, div_self hn.ne']
    exact le_max_right _ _

theorem mu6DlogProb : KeyaiFormal.Mu6DlogProb := by
  intro n _ _ Ω _ A q
  apply successProb_le
  apply successCount_le
  intro ω _
  have hfib : ∀ a : ZMod n, (univ.filter (fun x : ZMod n => id x = a)).card ≤ 1 := by
    intro a
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter, mem_univ, true_and, id] at hx hy
    rw [hx, hy]
  calc (univ.filter (fun x : ZMod n => (A ω).run (mu6 n) q x = id x)).card
      ≤ 1 + (Nat.card (mu6 n) * (q + 2).choose 2 + (q + 2)) :=
        agree_card_le n (mu6 n) (ZMod n) (A ω) q id 1 hfib
    _ ≤ 6 * (q + 2).choose 2 + (q + 2) + 1 := by
        have := mu6_card_le n
        have : Nat.card (mu6 n) * (q + 2).choose 2 ≤ 6 * (q + 2).choose 2 :=
          Nat.mul_le_mul_right _ this
        omega

theorem mu6DlogSqrt : KeyaiFormal.Mu6DlogSqrt := by
  intro n _ _ Ω _ A q ε hε
  have hP := mu6DlogProb n Ω A q
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h2 : (2 : ℝ) * ((q + 2).choose 2 : ℕ) = ((q : ℝ) + 2) * ((q : ℝ) + 1) := by
    exact_mod_cast two_mul_choose_two q
  have hX : ((6 * (q + 2).choose 2 + (q + 2) + 1 : ℕ) : ℝ) ≤ 3 * ((q : ℝ) + 2) ^ 2 := by
    push_cast
    nlinarith
  have hεn : ε * n ≤ 3 * ((q : ℝ) + 2) ^ 2 := by
    have h := hε.trans hP
    rw [le_div_iff₀ hn] at h
    linarith
  rcases le_or_gt ε 0 with he | he
  · rw [Real.sqrt_eq_zero'.2 (by linarith), zero_mul]
    positivity
  · rw [← Real.sqrt_mul (by linarith)]
    calc Real.sqrt (2 * ε * ((n : ℝ) / 6)) ≤ Real.sqrt (((q : ℝ) + 2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = (q : ℝ) + 2 := Real.sqrt_sq (by positivity)

end KeyaiFormal.ProofsMu6
