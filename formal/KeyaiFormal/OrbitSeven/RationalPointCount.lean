import KeyaiFormal.OrbitSeven.OrdinateReflection

/-! A point-count bound needing only the maximum size of an ordinate fibre. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

/-- The points over a finite field are finite, via the two affine
coordinates and the single point at infinity. -/
theorem finite_rational_points {K : Type*} [Field K] [Finite K] (W : Affine K) :
    Finite W.Point := by
  let T := {xy : K × K // W.Nonsingular xy.1 xy.2}
  letI : Finite (WithZero T) := (inferInstance : Finite (Option T))
  exact Finite.of_injective W.nonsingularPointEquiv W.nonsingularPointEquiv.injective

/-- At most three affine points for each ordinate and one point at infinity.
This coarse estimate avoids constructing a point-count certificate. -/
theorem card_le_three_field_add_one {K : Type*} [Field K] [DecidableEq K] [Finite K]
    (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) :
    Nat.card W.Point ≤ 3*Nat.card K+1 := by
  classical
  letI := Fintype.ofFinite K
  letI : Finite W.Point := finite_rational_points W
  letI := Fintype.ofFinite W.Point
  let t := Finset.univ.erase (0:W.Point)
  let y (P : W.Point) := (ordinate W P).getD 0
  have bound : t.card ≤ 3*(Finset.univ : Finset K).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f:=y) (fun _ _ => Finset.mem_univ _) 3
    intro r _
    apply (Finset.card_le_card (t:=Finset.univ.filter (fun P => ordinate W P=some r)) ?_).trans
      (OrdinateReflection.ordinate_fibre_card_le_three W h₁ h₂ h₃ Finset.univ r)
    intro P hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    cases P with
    | zero => exact False.elim ((Finset.mem_erase.mp hm).1 rfl)
    | some x v pt =>
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, congrArg some he⟩
  have count : t.card+1=Fintype.card W.Point := by
    simpa only [t,Finset.card_univ] using
      (Finset.card_erase_add_one (Finset.mem_univ (0:W.Point)))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp only [Finset.card_univ] at bound
  omega

end OrbitSeven
