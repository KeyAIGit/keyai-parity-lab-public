import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace OrbitSeven

variable {A : Type*} [AddCommGroup A]

/-- The nonzero elements of the cyclic subgroup of P, as a set in the ambient group. -/
def pointedSubgroup (P : A) : Set A := {Q | Q ∈ AddSubgroup.zmultiples P ∧ Q ≠ 0}

private theorem finite_order_seven (P : A) (h : addOrderOf P = 7) : IsOfFinAddOrder P :=
  addOrderOf_pos_iff.mp (h ▸ (by decide : 0 < 7))

/-- The two signed doubling orbits exhaust the punctured cyclic subgroup. -/
theorem mem_pointedSubgroup_seven_iff (P Q : A) (h : addOrderOf P = 7) :
    Q ∈ pointedSubgroup P ↔
      Q = P ∨ Q = 2 • P ∨ Q = 4 • P ∨ Q = -P ∨ Q = -(2 • P) ∨ Q = -(4 • P) := by
  classical
  have z (i j : ℕ) (hij : i+j=7) : i • P = -(j • P) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add_nsmul,hij,← h,addOrderOf_nsmul_eq_zero]
  have zp (n : ℕ) (hn : ¬7 ∣ n) : n • P ≠ 0 :=
    fun h₀ => hn (h ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h₀)
  constructor
  · rintro ⟨hmem,hn⟩
    have hrange := (finite_order_seven P h).mem_zmultiples_iff_mem_range_addOrderOf.mp hmem
    rw [h] at hrange
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hrange
    replace hi := Finset.mem_range.mp hi
    interval_cases i
    · simp_all
    · exact Or.inl (one_nsmul P)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (z 3 4 rfl)))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (z 5 2 rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa using z 6 1 rfl))))
  · have p1 : P ≠ 0 := by simpa using zp 1 (by decide)
    have p2 := zp 2 (by decide)
    have p4 := zp 4 (by decide)
    have h1 := AddSubgroup.mem_zmultiples P
    have h2 := AddSubgroup.nsmul_mem_zmultiples P 2
    have h4 := AddSubgroup.nsmul_mem_zmultiples P 4
    rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    exacts [⟨h1,p1⟩,⟨h2,p2⟩,⟨h4,p4⟩,⟨(AddSubgroup.zmultiples P).neg_mem h1,neg_ne_zero.mpr p1⟩,
      ⟨(AddSubgroup.zmultiples P).neg_mem h2,neg_ne_zero.mpr p2⟩,
      ⟨(AddSubgroup.zmultiples P).neg_mem h4,neg_ne_zero.mpr p4⟩]

theorem ncard_pointedSubgroup_seven (P : A) (h : addOrderOf P = 7) :
    (pointedSubgroup P).ncard = 6 := by
  classical
  let orbit := (Finset.range 7).image (fun n : ℕ => n • P)
  have hc : orbit.card = 7 := by
    change (Finset.image _ _).card = 7
    rw [Finset.card_image_of_injOn,Finset.card_range]
    intro i hi j hj he
    rw [nsmul_inj_mod,h,Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at he
    exact he
  have h0 : (0:A) ∈ orbit := Finset.mem_image.mpr ⟨0,by decide,zero_nsmul P⟩
  have he : pointedSubgroup P = (↑(orbit.erase 0) : Set A) := by
    ext Q
    have hmem := (finite_order_seven P h).mem_zmultiples_iff_mem_range_addOrderOf (y:=Q)
    rw [h] at hmem
    change (Q ∈ AddSubgroup.zmultiples P ∧ Q ≠ 0) ↔ Q ∈ orbit.erase 0
    rw [Finset.mem_erase]
    exact ⟨fun ⟨hm,hn⟩ => ⟨hn,hmem.mp hm⟩,fun ⟨hn,hm⟩ => ⟨hmem.mpr hm,hn⟩⟩
  rw [he,Set.ncard_coe_finset,Finset.card_erase_of_mem h0,hc]

theorem zmultiples_eq_of_mem_pointedSubgroup_seven {P Q : A} (h : addOrderOf P=7)
    (hQ : Q ∈ pointedSubgroup P) : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P := by
  have hfe : Finite (AddSubgroup.zmultiples P) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples,h]; decide)
  have hqorder : addOrderOf Q = 7 := by
    have hdvd := addOrderOf_dvd_of_mem_zmultiples hQ.1
    rw [h] at hdvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with h₁ | h₇
    · exact (hQ.2 (AddMonoid.addOrderOf_eq_one_iff.mp h₁)).elim
    · exact h₇
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hQ.1)
  rw [Nat.card_zmultiples,Nat.card_zmultiples,h,hqorder]

/-- Nonzero points at which an additive endomorphism acts by doubling. -/
def doublingEigenpoints (ρ : A →+ A) : Set A := {P | P ≠ 0 ∧ ρ P = 2 • P}

theorem doubling_on_zmultiples {ρ : A →+ A} {P Q : A} (hp : ρ P = 2 • P)
    (hq : Q ∈ AddSubgroup.zmultiples P) : ρ Q = 2 • Q := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
  rw [map_zsmul,hp,smul_comm]

theorem doublingEigenpoints_eq_of_six (ρ : A →+ A) (P : A) (hp : addOrderOf P = 7)
    (hρ : ρ P = 2 • P) (hc : (doublingEigenpoints ρ).ncard = 6) :
    doublingEigenpoints ρ = pointedSubgroup P := by
  symm
  apply Set.eq_of_subset_of_ncard_le
  · exact fun _ hQ => ⟨hQ.2, doubling_on_zmultiples hρ hQ.1⟩
  · rw [hc,ncard_pointedSubgroup_seven P hp]
  · exact Set.finite_of_ncard_pos (hc ▸ (by decide : 0 < 6))

/-- Order-seven cyclic subgroups carried into themselves by a specified endomorphism. -/
def stableSevenSubgroups (ρ : A →+ A) : Set (AddSubgroup A) :=
  {H | (∃ P, addOrderOf P = 7 ∧ H = AddSubgroup.zmultiples P) ∧
    ∀ Q ∈ H, ρ Q ∈ H}

private theorem eigenpoint_order {ρ : A →+ A} (h3 : ∀ P, ρ (ρ (ρ P)) = P)
    {P : A} (he : P ∈ doublingEigenpoints ρ) : addOrderOf P = 7 := by
  have h : 8 • P = P := by
    calc
      8 • P = 2 • (2 • (2 • P)) := by simp only [smul_smul]; rfl
      _ = ρ (ρ (ρ P)) := by simp only [he.2,map_nsmul]
      _ = P := h3 P
  have hzero : 7 • P = 0 := add_right_cancel (b:=P) (by
    simpa only [← succ_nsmul,zero_add] using h)
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact addOrderOf_eq_prime hzero he.1

theorem stable_multiplier {ρ : A →+ A} (h3 : ∀ P, ρ (ρ (ρ P)) = P)
    {P : A} (h : addOrderOf P = 7) (hn : ρ P ≠ P) (hm : ρ P ∈ AddSubgroup.zmultiples P) :
    ρ P = 2 • P ∨ (ρ.comp ρ) P = 2 • P := by
  classical
  have hrange := (finite_order_seven P h).mem_zmultiples_iff_mem_range_addOrderOf.mp hm
  rw [h] at hrange
  obtain ⟨c,hc,hact⟩ := Finset.mem_image.mp hrange
  replace hc := Finset.mem_range.mp hc
  have hcub : (c*(c*c)) • P = (1:ℕ) • P := by
    calc
      _ = c • (c • (c • P)) := by simp only [smul_smul]
      _ = ρ (ρ (ρ P)) := by simp only [← hact, map_nsmul]
      _ = (1:ℕ) • P := by rw [h3,one_nsmul]
  rw [nsmul_inj_mod,h] at hcub
  have hcases : c=1 ∨ c=2 ∨ c=4 := by
    interval_cases c <;> norm_num at *
  rcases hcases with rfl|rfl|rfl
  · exact (hn (by simpa using hact.symm)).elim
  · exact Or.inl hact.symm
  · right
    change ρ (ρ P) = 2 • P
    rw [← hact, map_nsmul, ← hact, smul_smul, nsmul_inj_mod, h]
    decide

private theorem quadruple_of_square_doubles {ρ : A →+ A} (h3 : ∀ P, ρ (ρ (ρ P)) = P)
    {P : A} (h : (ρ.comp ρ) P = 2 • P) : ρ P = 4 • P := by
  calc
    _ = (ρ.comp ρ) ((ρ.comp ρ) P) := by
      change ρ P = ρ (ρ (ρ (ρ P)))
      rw [h3 P]
    _ = 4 • P := by rw [h,map_nsmul,h,smul_smul]; rfl

/-- Stability of a cyclic subgroup of order seven is detected at any one
    generator, for a period-three action that does not fix that generator. -/
theorem stableSevenSubgroups_iff_double {ρ : A →+ A} (h3 : ∀ P, ρ (ρ (ρ P)) = P)
    {P : A} (hp : addOrderOf P = 7) (hn : ρ P ≠ P) :
    AddSubgroup.zmultiples P ∈ stableSevenSubgroups ρ ↔
      ρ P = 2 • P ∨ (ρ.comp ρ) P = 2 • P := by
  constructor
  · exact fun h => stable_multiplier h3 hp hn (h.2 P (AddSubgroup.mem_zmultiples P))
  · intro h
    refine ⟨⟨P,hp,rfl⟩,?_⟩
    rintro Q ⟨k,rfl⟩
    rw [map_zsmul]
    apply (AddSubgroup.zmultiples P).zsmul_mem
    rcases h with h|h
    · rw [h]
      exact AddSubgroup.nsmul_mem_zmultiples P 2
    · rw [quadruple_of_square_doubles h3 h]
      exact AddSubgroup.nsmul_mem_zmultiples P 4

/-- An order-three action without nonzero fixed seven-torsion has two invariant order-seven
    subgroups when both nontrivial doubling eigensets have six points. -/
theorem ncard_stableSevenSubgroups (ρ : A →+ A) (h3 : ∀ P, ρ (ρ (ρ P)) = P)
    (hfix : ∀ P, addOrderOf P = 7 → ρ P ≠ P)
    (hcard1 : (doublingEigenpoints ρ).ncard = 6)
    (hcard2 : (doublingEigenpoints (ρ.comp ρ)).ncard = 6) :
    (stableSevenSubgroups ρ).ncard = 2 := by
  classical
  let σ := ρ.comp ρ
  have h3' (P : A) : σ (σ (σ P)) = P := by
    change ρ (ρ (ρ (ρ (ρ (ρ P))))) = P
    rw [h3,h3]
  obtain ⟨P,hP⟩ : (doublingEigenpoints ρ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    omega
  obtain ⟨Q,hQ⟩ : (doublingEigenpoints σ).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    change (doublingEigenpoints (ρ.comp ρ)).ncard ≠ 0
    omega
  have p7 := eigenpoint_order h3 hP
  have q7 := eigenpoint_order h3' hQ
  let HP := AddSubgroup.zmultiples P
  let HQ := AddSubgroup.zmultiples Q
  have fixedP := doublingEigenpoints_eq_of_six ρ P p7 hP.2 hcard1
  have fixedQ := doublingEigenpoints_eq_of_six σ Q q7 hQ.2 hcard2
  have distinct : HP ≠ HQ := by
    intro eq
    have hmem : Q ∈ HP := by rw [eq]; exact AddSubgroup.mem_zmultiples Q
    have hpQ : Q ∈ pointedSubgroup P := ⟨hmem,hQ.1⟩
    have a := (fixedP.symm ▸ hpQ : Q ∈ doublingEigenpoints ρ).2
    have b := quadruple_of_square_doubles h3 hQ.2
    have m := a.symm.trans b
    rw [nsmul_inj_mod,q7] at m
    norm_num at m
  have eq : stableSevenSubgroups ρ = {HP,HQ} := by
    ext H
    constructor
    · rintro ⟨⟨R,r7,rfl⟩,hR⟩
      have rn : R ≠ 0 := by rintro rfl; simp at r7
      rcases stable_multiplier h3 r7 (hfix R r7) (hR R (AddSubgroup.mem_zmultiples R)) with h|h
      · apply Or.inl
        exact zmultiples_eq_of_mem_pointedSubgroup_seven p7 (fixedP ▸ (show R ∈ doublingEigenpoints ρ from ⟨rn,h⟩))
      · apply Or.inr
        exact zmultiples_eq_of_mem_pointedSubgroup_seven q7 (fixedQ ▸ (show R ∈ doublingEigenpoints σ from ⟨rn,h⟩))
    · rintro (rfl | rfl)
      · exact (stableSevenSubgroups_iff_double h3 p7 (hfix P p7)).mpr (Or.inl hP.2)
      · exact (stableSevenSubgroups_iff_double h3 q7 (hfix Q q7)).mpr (Or.inr hQ.2)
  rw [eq,Set.ncard_pair distinct]

end OrbitSeven
