import KeyaiFormal.StatementsC37
import KeyaiFormal.ProofsF3F4a
/-! Relabelling signs with exceptional inputs and comparing square roots over a field. -/

namespace KeyaiFormal.ProofsC37

open Finset KeyaiFormal

theorem relabelPred_iff {X : Type*} (sigma b : X → ℤ) (c : X → Option ℤ) (P : X → ℤ) (x : X)
    (v : ℤ) (hcx : c x = some v) (hv : v = 1 ∨ v = -1) (hs : sigma x = v * b x) :
    (relabelPred c P x = sigma x ↔ P x = b x) ∧ (relabelPred c P x = b x ↔ P x = sigma x) := by
  have hrel : relabelPred c P x = v * P x := by
    simp only [relabelPred, hcx]
  rw [hrel, hs]
  rcases hv with rfl | rfl
  · simp
  · constructor
    · constructor
      · intro h; linarith
      · intro h; rw [h]
    · constructor
      · intro h; linarith
      · intro h; rw [h]; ring

theorem card_filter_le_add {X : Type*} [Fintype X] (Ω : Finset X) (p q : X → Prop)
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, x ∉ Ω → (p x ↔ q x)) :
    (univ.filter q).card ≤ (univ.filter p).card + Ω.card := by
  classical
  have hsub : univ.filter q ⊆ univ.filter p ∪ Ω := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_union, mem_filter]
    by_cases hxΩ : x ∈ Ω
    · exact Or.inr hxΩ
    · exact Or.inl ⟨mem_univ x, (hpq x hxΩ).mpr hx.2⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem advantage_step (N a a' w ε δ : ℝ) (hw : w ≤ δ * N) (ha : (1 / 2 + ε) * N ≤ a)
    (hle : a ≤ a' + w) : (1 / 2 + (ε - δ)) * N ≤ a' := by
  nlinarith

theorem relabelDefect : KeyaiFormal.RelabelDefect := by
  intro X _ sigma b c Ω hc hΩ P ε δ hδ
  have hpt : ∀ x, x ∉ Ω →
      (relabelPred c P x = sigma x ↔ P x = b x) ∧ (relabelPred c P x = b x ↔ P x = sigma x) := by
    intro x hx
    obtain ⟨v, hcx, hs⟩ := hΩ x hx
    exact relabelPred_iff sigma b c P x v hcx (hc x v hcx) hs
  refine ⟨?_, ?_, ?_⟩
  · intro hA
    have hle := card_filter_le_add Ω (fun x => relabelPred c P x = sigma x)
      (fun x => P x = b x) (fun x hx => (hpt x hx).1)
    have hleR : ((univ.filter (fun x => P x = b x)).card : ℝ) ≤
        ((univ.filter (fun x => relabelPred c P x = sigma x)).card : ℝ) + (Ω.card : ℝ) := by
      exact_mod_cast hle
    exact advantage_step _ _ _ _ ε δ hδ hA hleR
  · intro hA
    have hle := card_filter_le_add Ω (fun x => relabelPred c P x = b x)
      (fun x => P x = sigma x) (fun x hx => (hpt x hx).2)
    have hleR : ((univ.filter (fun x => P x = sigma x)).card : ℝ) ≤
        ((univ.filter (fun x => relabelPred c P x = b x)).card : ℝ) + (Ω.card : ℝ) := by
      exact_mod_cast hle
    exact advantage_step _ _ _ _ ε δ hδ hA hleR
  · intro hempty
    subst hempty

    have hdef : ∀ x, ∃ v, c x = some v ∧ sigma x = v * b x := fun x => hΩ x (notMem_empty x)
    set c' : X → ℤ := fun x => (c x).getD 1 with hc'def
    have hcx : ∀ x, c x = some (c' x) := by
      intro x
      obtain ⟨v, hv, _⟩ := hdef x
      simp [hc'def, hv]
    have hc' : ∀ x, c' x = 1 ∨ c' x = -1 := fun x => hc x (c' x) (hcx x)
    have hsq : ∀ x, c' x * c' x = 1 := by
      intro x
      rcases hc' x with h | h <;> rw [h] <;> norm_num
    have hs : ∀ x, sigma x = c' x * b x := by
      intro x
      obtain ⟨v, hv, hsv⟩ := hdef x
      rw [hcx x, Option.some.injEq] at hv
      rw [hsv, hv]
    have hb : ∀ x, b x = c' x * sigma x := by
      intro x
      rw [hs x, ← mul_assoc, hsq x, one_mul]
    have hrel : ∀ x, relabelPred c P x = c' x * P x := by
      intro x
      simp only [relabelPred, hcx x]
    simp only [hrel]
    exact ⟨ProofsF3F4a.relabel X sigma c' b P hc' hs, ProofsF3F4a.relabel X b c' sigma P hc' hb⟩

theorem sqrtBranch : KeyaiFormal.SqrtBranch := by
  intro K _ M R s s' hR hM hs hs'
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hR
    rw [← hs]
    ring
  have hs'0 : s' ≠ 0 := by
    rintro rfl
    apply hR
    rw [← hs']
    ring
  have hMs : (M / s) ^ 2 = 1 := by
    rw [div_pow, hM, hs, div_self hR]
  have hss : (s / s') ^ 2 = 1 := by
    rw [div_pow, hs, hs', div_self hR]
  refine ⟨sq_eq_one_iff.mp hMs, sq_eq_one_iff.mp hss, ?_⟩
  field_simp

end KeyaiFormal.ProofsC37
