import KeyaiFormal.OrbitSeven.GeneratorOrbit
import KeyaiFormal.OrbitSeven.OrbitLabels

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

private theorem separator_double {P : W.Point} (hp : addOrderOf P = 7) {d : ℕ}
    (h : OrbitSeparator W h₁ h₂ h₃ P d) : OrbitSeparator W h₁ h₂ h₃ (2 • P) d := by
  obtain ⟨f,b,p1,p2,p4,m1,m2,m4⟩ := h
  have d2 : 2 • (2 • P) = 4 • P := by rw [smul_smul]; rfl
  have d4 : 4 • (2 • P) = P := by
    calc
      _ = (1:ℕ) • P := by rw [smul_smul,nsmul_inj_mod,hp]; decide
      _ = _ := one_nsmul P
  refine ⟨f,b,p2,?_,?_,m2,?_,?_⟩
  all_goals first | simpa only [d2,d4] using p4 | simpa only [d2,d4] using p1 |
    simpa only [d2,d4] using m4 | simpa only [d2,d4] using m1

omit [DecidableEq K] in
private theorem neg_hasValue {f : W.CoordinateRing} {v : K} {P : W.Point}
    (hv : HasValue W f v P) : HasValue W (-f) (-v) P := by
  cases P with
  | zero => exact False.elim hv
  | some x y p =>
    change evalPoint W p.1 (-f) = -v
    rw [map_neg]
    exact congrArg Neg.neg hv

private theorem pole_bound_neg {R : Type*} [CommRing R] {t : R} {d : ℕ} {f : Localization.Away t}
    (h : PoleTest.PoleAtMost t d f) : PoleTest.PoleAtMost t d (-f) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨-g,?_⟩
  rw [map_neg,mul_neg,hg]

private theorem separator_neg {P : W.Point} {d : ℕ}
    (h : OrbitSeparator W h₁ h₂ h₃ P d) : OrbitSeparator W h₁ h₂ h₃ (-P) d := by
  obtain ⟨f,b,p1,p2,p4,m1,m2,m4⟩ := h
  have nb : HasPoleAtMost W h₁ h₂ h₃ (-f) d := by
    unfold HasPoleAtMost
    rw [map_neg]
    exact pole_bound_neg b
  refine ⟨-f,nb,?_,?_,?_,?_,?_,?_⟩
  · simpa only [neg_neg] using neg_hasValue W m1
  · simpa only [smul_neg,neg_neg] using neg_hasValue W m2
  · simpa only [smul_neg,neg_neg] using neg_hasValue W m4
  · simpa only [neg_neg] using neg_hasValue W p1
  · simpa only [smul_neg,neg_neg] using neg_hasValue W p2
  · simpa only [smul_neg,neg_neg] using neg_hasValue W p4

private theorem transfer_separator {P Q : W.Point} (hp : addOrderOf P = 7)
    (hq : Q ∈ pointedSubgroup P) {d : ℕ} (h : OrbitSeparator W h₁ h₂ h₃ P d) :
    OrbitSeparator W h₁ h₂ h₃ Q d := by
  have h2 := separator_double W h₁ h₂ h₃ hp h
  have h2mem := (mem_pointedSubgroup_seven_iff P (2 • P) hp).mpr (Or.inr (Or.inl rfl))
  have h2ord : addOrderOf (2 • P) = 7 := by
    rw [← Nat.card_zmultiples,zmultiples_eq_of_mem_pointedSubgroup_seven hp h2mem,Nat.card_zmultiples,hp]
  have h4 : OrbitSeparator W h₁ h₂ h₃ (4 • P) d := by
    change OrbitSeparator W h₁ h₂ h₃ ((2*2:ℕ) • P) d
    rw [mul_smul]
    exact separator_double W h₁ h₂ h₃ h2ord h2
  rcases (mem_pointedSubgroup_seven_iff P Q hp).mp hq with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [h,h2,h4,separator_neg W h₁ h₂ h₃ h,separator_neg W h₁ h₂ h₃ h2,separator_neg W h₁ h₂ h₃ h4]

/-- Changing generators either cycles each of the two triples or interchanges them.
    The same bound exists for every marking of a cyclic subgroup of order seven. -/
theorem orbitSeparator_generator_iff {P Q : W.Point} (hp : addOrderOf P = 7)
    (hQ : Q ∈ pointedSubgroup P) (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔ OrbitSeparator W h₁ h₂ h₃ Q d := by
  have heq := zmultiples_eq_of_mem_pointedSubgroup_seven hp hQ
  have hq : addOrderOf Q = 7 := by rw [← Nat.card_zmultiples,heq,Nat.card_zmultiples,hp]
  have hpQ : P ∈ pointedSubgroup Q :=
    ⟨heq ▸ AddSubgroup.mem_zmultiples P,by rintro rfl; simp at hp⟩
  exact ⟨transfer_separator W h₁ h₂ h₃ hp hQ,transfer_separator W h₁ h₂ h₃ hq hpQ⟩

end OrbitSeven
