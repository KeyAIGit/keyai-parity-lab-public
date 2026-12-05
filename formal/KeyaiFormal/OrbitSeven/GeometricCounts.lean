import KeyaiFormal.OrbitSeven.PoleLoci
import KeyaiFormal.OrbitSeven.CurveClassification
import KeyaiFormal.OrbitSeven.RotationFixed
import KeyaiFormal.OrbitSeven.CMEigenCount
import KeyaiFormal.OrbitSeven.SevenTorsionCount
import KeyaiFormal.OrbitSeven.SevenLines

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
variable (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

omit [DecidableEq K] in
theorem cubic_multiplier_exists : ∃ z : K, z^2+z+1=0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (show 0 < 2 by decide)
  refine ⟨(u-1)/2, ?_⟩
  linear_combination hu / 4

private theorem two_stable (z : K) (hq : z^2+z+1=0) (hz : z^3=1) (hn : z≠1) :
    (stableSevenSubgroups (cubeRotation W h₁ h₂ h₃ h₄ z hz).toAddMonoidHom).ncard = 2 := by
  let ρ := (cubeRotation W h₁ h₂ h₃ h₄ z hz).toAddMonoidHom
  have hz' : (z^2)^3 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  have hq' : (z^2)^2+z^2+1 = 0 := by linear_combination z * hz + hq
  have eq : ρ.comp ρ = (cubeRotation W h₁ h₂ h₃ h₄ (z^2) hz').toAddMonoidHom := by
    ext P
    exact cubeRotation_square_apply W h₁ h₂ h₃ h₄ z hz P
  apply ncard_stableSevenSubgroups ρ (cubeRotation_cube_apply W h₁ h₂ h₃ h₄ z hz)
    (cubeRotation_ne_self_of_seven W h₁ h₂ h₃ h₄ z hz hn)
    (six_rotation_eigenpoints W h₁ h₂ h₃ h₄ z hq hz)
  rw [eq]
  exact six_rotation_eigenpoints W h₁ h₂ h₃ h₄ _ hq' hz'

open Classical in
omit [IsAlgClosed K] in
private theorem threshold_on_line (z : K) (hz : z^3=1) (hn : z≠1) (P : W.Point)
    (hp : addOrderOf P=7) (d : ℕ) :
    OrbitSeparator W h₁ h₂ h₃ P d ↔
    (if AddSubgroup.zmultiples P ∈ stableSevenSubgroups
      (cubeRotation W h₁ h₂ h₃ h₄ z hz).toAddMonoidHom then 3 else 7) ≤ d := by
  rw [cm_order_seven_separator W h₁ h₂ h₃ h₄ z hz hn P hp d]
  have iff' := stableSevenSubgroups_iff_double
    (ρ := (cubeRotation W h₁ h₂ h₃ h₄ z hz).toAddMonoidHom)
    (cubeRotation_cube_apply W h₁ h₂ h₃ h₄ z hz) hp
    (cubeRotation_ne_self_of_seven W h₁ h₂ h₃ h₄ z hz hn P hp)
  simp only [iff']
  rfl

/-- On a smooth short j-zero curve over an algebraically closed characteristic-zero
    field, two of the eight subgroups have minimum three, and the other six have
    minimum seven. The count is derived from the curve and its group law. -/
theorem geometric_counts (hj : W.j=0) :
    (linesAtMinimum W h₁ h₂ h₃ 3).ncard = 2 ∧
    (linesAtMinimum W h₁ h₂ h₃ 7).ncard = 6 ∧
    (sevenLines W.Point).ncard = 8 ∧ (sevenTorsionSet W.Point).ncard = 49 := by
  classical
  letI : W.IsShortNF := ⟨h₁,h₂,h₃⟩
  have hc := W.j_eq_zero_iff.mp hj
  rw [W.c₄_of_isShortNF] at hc
  have h₄ : W.a₄=0 := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  obtain ⟨z,hq⟩ := cubic_multiplier_exists (K:=K)
  have hz : z^3=1 := by linear_combination (z-1)*hq
  have hn : z ≠ 1 := by rintro rfl; norm_num at hq
  let stable := stableSevenSubgroups (cubeRotation W h₁ h₂ h₃ h₄ z hz).toAddMonoidHom
  have ht (P : W.Point) (hp : addOrderOf P=7) (d : ℕ) :
      OrbitSeparator W h₁ h₂ h₃ P d ↔
        (if AddSubgroup.zmultiples P ∈ stable then 3 else 7) ≤ d :=
    threshold_on_line W h₁ h₂ h₃ h₄ z hz hn P hp d
  have h₃s : linesAtMinimum W h₁ h₂ h₃ 3 = stable := by
    ext H
    constructor
    · rintro ⟨P,hp,rfl,hm⟩
      by_contra hn'
      have h := (ht P hp 3).mp ((hm 3).mpr le_rfl)
      change (if AddSubgroup.zmultiples P ∈ stable then 3 else 7) ≤ 3 at h
      simp [hn'] at h
    · intro h
      obtain ⟨P,hp,eq⟩ := h.1
      refine ⟨P,hp,eq,fun d => ?_⟩
      have hh : AddSubgroup.zmultiples P ∈ stable := eq ▸ h
      simpa only [if_pos hh] using ht P hp d
  have h₇s : linesAtMinimum W h₁ h₂ h₃ 7 = sevenLines W.Point \ stable := by
    ext H
    constructor
    · rintro ⟨P,hp,rfl,hm⟩
      refine ⟨⟨P,hp,rfl⟩,fun h => ?_⟩
      have hbad : 7 ≤ 3 := (hm 3).mp ((ht P hp 3).mpr (by rw [if_pos h]))
      omega
    · rintro ⟨⟨P,hp,rfl⟩,hn'⟩
      exact ⟨P,hp,rfl,fun d => by simpa only [if_neg hn'] using ht P hp d⟩
  have hs := two_stable W h₁ h₂ h₃ h₄ z hq hz hn
  obtain ⟨hf,hu⟩ := ThreeDoublings.seven_torsion_bound W h₁ h₂ h₃ h₄
    (cm_constant_ne_zero W h₁ h₂ h₃ h₄)
  obtain ⟨h49,h8,h6⟩ := sevenCounts_of_stable_pair _ hf (lt_of_le_of_lt hu (by decide)) hs
  exact ⟨h₃s ▸ hs,h₇s ▸ h6,h8,h49⟩

end OrbitSeven
