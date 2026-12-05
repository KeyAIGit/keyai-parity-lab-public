import KeyaiFormal.OrbitSeven.FreePoleRank
import KeyaiFormal.OrbitSeven.FreePoleUpper

/-! Exact minimum of the degree of a rational map separating an order-seven
doubling orbit from its negative, when poles can lie anywhere on the curve. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.FreePole

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K]
variable (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

include h₁ h₂ h₃ in
/-- Pole length on the actual curve and field-extension degree agree for the
explicit separator. Any other separator has field-extension rank at least three. -/
theorem exact_free_separator (P : W.Point) (hp : addOrderOf P=7) :
    ∃ F : W.FunctionField,
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F 3 ∧
      (∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
        HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q)) ∧
      Module.Finite (IntermediateField.adjoin K {F}) W.FunctionField ∧
      Module.finrank (IntermediateField.adjoin K {F}) W.FunctionField = 3 := by
  obtain ⟨T⟩ := exists_sevenTriple W h₁ h₃ P hp
  let F := separator W T.s T.t
  have vals := separator_orbit_values W h₁ h₃ T
  have hne : F ≠ 0 := by
    intro e
    have v := (vals P (Set.mem_insert _ _)).1
    change HasFiniteValue W F 1 P at v
    rw [e,T.eq₀] at v
    have z : HasFiniteValue W 0 0 (Point.some _ _ T.p₀) := by
      exact ⟨0,1,by rw [map_one]; exact one_ne_zero,by rw [map_zero,zero_mul],by rw [map_zero,zero_mul]⟩
    exact one_ne_zero (finite_value_unique W v z)
  let L := IntermediateField.adjoin K {F}
  obtain ⟨hfin,hub⟩ := separator_degree_upper W h₁ h₂ h₃ hne
  haveI : Module.Finite L W.FunctionField := hfin
  have hl : (3 : Cardinal) ≤ Module.rank L W.FunctionField :=
    three_le_rank W h₁ h₃ P hp F vals
  have hl' : 3 ≤ Module.finrank L W.FunctionField := by
    rw [← Module.finrank_eq_rank] at hl
    exact_mod_cast hl
  exact ⟨F,separator_pole_length W h₁ h₂ h₃ T,vals,hfin,le_antisymm hub hl'⟩

include h₁ h₂ h₃ in
/-- A rational separator on the six marked points exists with field degree at
most d if and only if d≥3. The full function-field rank excludes infinite degree. -/
theorem free_separator_iff (P : W.Point) (hp : addOrderOf P=7) (d : ℕ) :
    (∃ F : W.FunctionField,
      (∀ Q ∈ ({P,2 • P,4 • P} : Set W.Point),
        HasFiniteValue W F 1 Q ∧ HasFiniteValue W F (-1) (-Q)) ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d : Cardinal)) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨F,vals,hd⟩
    exact_mod_cast (three_le_rank W h₁ h₃ P hp F vals).trans hd
  · intro hd
    obtain ⟨F,_,vals,hf,hr⟩ := exact_free_separator W h₁ h₂ h₃ P hp
    letI := hf
    refine ⟨F,vals,?_⟩
    rw [←Module.finrank_eq_rank,hr]
    exact_mod_cast hd

end OrbitSeven.FreePole
