import Mathlib
import KeyaiFormal.StatementsOrbitInv

/-!
Proofs of the four statements about orbit invariance.
-/

namespace KeyaiFormal.ProofsOrbitInv

open KeyaiFormal Finset

/-- In a finite group of order `n`, `a • Q` for `a : ℕ` depends only on `(a : ZMod n)`. -/
lemma nsmul_congr {A : Type*} [AddCommGroup A] [Fintype A] {n : ℕ}
    (hA : Fintype.card A = n) {a b : ℕ} (h : (a : ZMod n) = (b : ZMod n)) (Q : A) :
    a • Q = b • Q := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  subst hA
  rw [← mod_card_nsmul, h, mod_card_nsmul]

/-- Invariance under `u` gives invariance under every power of `u`. -/
lemma inv_pow {M β : Type*} [Monoid M] {u : M} {F : M → β} (hF : ∀ k, F (u * k) = F k)
    (i : ℕ) (k : M) : F (u ^ i * k) = F k := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, hF, ih]

/-- The `u`-invariant functions on `(ZMod n)ˣ`. -/
def invSub (n : ℕ) (u : (ZMod n)ˣ) : Submodule ℂ ((ZMod n)ˣ → ℂ) where
  carrier := {F | ∀ k, F (u * k) = F k}
  add_mem' := by
    intro a b ha hb k
    simp only [Set.mem_setOf_eq] at ha hb
    simp [ha k, hb k]
  zero_mem' := by
    intro k
    simp
  smul_mem' := by
    intro c a ha k
    simp only [Set.mem_setOf_eq] at ha
    simp [ha k]

theorem invariantCharSpan : KeyaiFormal.InvariantCharSpan := by
  intro n _ u F
  classical
  letI : Fintype (MulChar (ZMod n) ℂ) := Fintype.ofFinite _
  constructor
  · intro hF
    let v : MulChar (ZMod n) ℂ → ((ZMod n)ˣ → ℂ) := fun χ k => χ (k : ZMod n)
    have hli : LinearIndependent ℂ v := by
      let ψ : MulChar (ZMod n) ℂ → ((ZMod n)ˣ →* ℂ) :=
        fun χ => χ.toMonoidHom.comp (Units.coeHom (ZMod n))
      have hψ : Function.Injective ψ := by
        intro χ χ' h
        ext k
        exact DFunLike.congr_fun h k
      exact (linearIndependent_monoidHom (ZMod n)ˣ ℂ).comp ψ hψ
    have hcard : Fintype.card (MulChar (ZMod n) ℂ) = Module.finrank ℂ ((ZMod n)ˣ → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card,
        MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity, Nat.card_eq_fintype_card]
    have htop : Submodule.span ℂ (Set.range v) = ⊤ := hli.span_eq_top_of_card_eq_finrank hcard
    have hmem : F ∈ Submodule.span ℂ (Set.range v) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    have hroot : ∀ χ : MulChar (ZMod n) ℂ, χ (u : ZMod n) ^ orderOf u = 1 := by
      intro χ
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    have hFeq : F = ∑ χ ∈ univ.filter (fun χ : MulChar (ZMod n) ℂ => χ (u : ZMod n) = 1),
        c χ • v χ := by
      funext k
      have hd : (orderOf u : ℂ) ≠ 0 := by exact_mod_cast (orderOf_pos u).ne'
      apply mul_left_cancel₀ hd
      calc (orderOf u : ℂ) * F k = ∑ i ∈ range (orderOf u), F (u ^ i * k) := by
            rw [Finset.sum_congr rfl (fun i _ => inv_pow hF i k), sum_const, card_range,
              nsmul_eq_mul]
        _ = ∑ i ∈ range (orderOf u), ∑ χ, c χ * (χ (u : ZMod n) ^ i * χ (k : ZMod n)) := by
            refine sum_congr rfl (fun i _ => ?_)
            rw [← hc]
            simp [v, Finset.sum_apply, map_mul, map_pow]
        _ = ∑ χ, c χ * χ (k : ZMod n) * ∑ i ∈ range (orderOf u), χ (u : ZMod n) ^ i := by
            rw [sum_comm]
            refine sum_congr rfl (fun χ _ => ?_)
            rw [mul_sum]
            refine sum_congr rfl (fun i _ => ?_)
            ring
        _ = ∑ χ, if χ (u : ZMod n) = 1 then (orderOf u : ℂ) * (c χ * χ (k : ZMod n))
              else 0 := by
            refine sum_congr rfl (fun χ _ => ?_)
            split_ifs with h
            · simp only [h, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
              ring
            · rw [geom_sum_eq h, hroot χ, sub_self, zero_div, mul_zero]
        _ = (orderOf u : ℂ) *
              (∑ χ ∈ univ.filter (fun χ : MulChar (ZMod n) ℂ => χ (u : ZMod n) = 1),
                c χ • v χ) k := by
            rw [← sum_filter, Finset.sum_apply, mul_sum]
            simp [v]
    rw [hFeq]
    refine Submodule.sum_mem _ (fun χ hχ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨⟨χ, (mem_filter.1 hχ).2⟩, rfl⟩
  · intro hF
    have hle : Submodule.span ℂ
        (Set.range (fun χ : {χ : MulChar (ZMod n) ℂ // χ (u : ZMod n) = 1} =>
          fun k : (ZMod n)ˣ => χ.1 (k : ZMod n))) ≤ invSub n u := by
      rw [Submodule.span_le]
      rintro _ ⟨χ, rfl⟩ k
      simp [map_mul, χ.2]
    exact hle hF

theorem mulCharTrivialIff : KeyaiFormal.MulCharTrivialIff := by
  intro n _ u χ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod n)ˣ)
  have hpowg : ∀ x : (ZMod n)ˣ, ∃ k : ℕ, g ^ k = x := fun x =>
    Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.2 (hg x))
  have hog : orderOf g = n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hm : 0 < n - 1 := by
    have := (Fact.out : n.Prime).two_le
    omega
  obtain ⟨a, rfl⟩ := hpowg u
  have hdiv : (n - 1) / orderOf (g ^ a) = Nat.gcd (n - 1) a := by
    rw [orderOf_pow, hog]
    exact Nat.div_div_self (Nat.gcd_dvd_left _ _) hm.ne'
  rw [hdiv]
  have hχord : orderOf χ = orderOf (χ (g : ZMod n)) := by
    refine orderOf_eq_orderOf_iff.mpr (fun k => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [← MulChar.pow_apply_coe, h, MulChar.one_apply_coe]
    · refine MulChar.ext (fun x => ?_)
      obtain ⟨j, rfl⟩ := hpowg x
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, Units.val_pow_eq_pow_val, map_pow,
        ← pow_mul, mul_comm, pow_mul, h, one_pow]
  have he : orderOf (χ (g : ZMod n)) ∣ n - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← Units.val_pow_eq_pow_val, ← hog,
      pow_orderOf_eq_one, Units.val_one, map_one]
  rw [Units.val_pow_eq_pow_val, map_pow, hχord, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩

theorem invariantConstOfFull : KeyaiFormal.InvariantConstOfFull := by
  intro n _ u hu β F hF k k'
  have htop : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hgen : ∀ x : (ZMod n)ˣ, ∃ m : ℕ, u ^ m = x := fun x =>
    Submonoid.mem_powers_iff _ _ |>.mp
      (mem_powers_iff_mem_zpowers.2 (htop ▸ Subgroup.mem_top x))
  have hone : ∀ x, F x = F 1 := by
    intro x
    obtain ⟨m, rfl⟩ := hgen x
    simpa using inv_pow hF m 1
  rw [hone k, hone k']

theorem invariantFibreCard : KeyaiFormal.InvariantFibreCard := by
  intro A _ _ _ n _ hA u β _ F hF Q hQ
  have hord : addOrderOf Q = n := by
    have hd : addOrderOf Q ∣ n := hA ▸ addOrderOf_dvd_card
    rcases (Fact.out : n.Prime).eq_one_or_self_of_dvd _ hd with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) hQ
    · exact h
  let g : (ZMod n)ˣ → A := fun w => (w : ZMod n).val • Q
  have hg : Function.Injective g := by
    intro w w' hww
    simp only [g] at hww
    rw [nsmul_eq_nsmul_iff_modEq, hord] at hww
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 hww
    simp only [ZMod.natCast_val, ZMod.cast_id', id] at h
    exact Units.ext h
  have hstep : ∀ w : (ZMod n)ˣ, g (u * w) = (u : ZMod n).val • g w := by
    intro w
    simp only [g, smul_smul]
    apply nsmul_congr hA
    push_cast
    simp [ZMod.natCast_val]
  have hinv : ∀ m : ℕ, F (g (u ^ m)) = F Q := by
    intro m
    induction m with
    | zero =>
      have h1 : g 1 = Q := by
        simp only [g, Units.val_one]
        conv_rhs => rw [← one_nsmul Q]
        apply nsmul_congr hA
        simp
      rw [pow_zero, h1]
    | succ m ih => rw [pow_succ', hstep, hF, ih]
  have hsub : (range (orderOf u)).image (fun m => g (u ^ m)) ⊆
      univ.filter (fun P => F P = F Q) := by
    intro P hP
    obtain ⟨m, -, rfl⟩ := mem_image.1 hP
    simp [hinv m]
  have hcard : ((range (orderOf u)).image (fun m => g (u ^ m))).card = orderOf u := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    exact pow_injOn_Iio_orderOf (by simpa using ha) (by simpa using hb) (hg hab)
  calc orderOf u = _ := hcard.symm
    _ ≤ _ := card_le_card hsub

end KeyaiFormal.ProofsOrbitInv
