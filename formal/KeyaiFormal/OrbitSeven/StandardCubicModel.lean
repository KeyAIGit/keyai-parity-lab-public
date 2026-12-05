import KeyaiFormal.OrbitSeven.StandardCubicOrdinateBound

/-! Literal standard short model. Primality and two group-order
identifications are the externally supplied parameter facts. -/
open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven.StandardCubicModel
open IntervalParameters StandardOrder CubicOrbitAgreement

/-- The coefficients give y² = x³ + 7 over the published coordinate field. -/
def curve : Affine (ZMod p) := ⟨0,0,0,0,7⟩

/-- Integer checks for the coordinate characteristic. -/
theorem arithmetic : 3<p ∧ 3 ∣ (p-1) := by decide

instance smooth [Fact p.Prime] : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have val : curve.Δ = -((21168:ℕ) : ZMod p) := by
    norm_num [curve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  rw [val,neg_ne_zero]
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by decide : 21168<p)
    ((ZMod.natCast_eq_zero_iff 21168 p).mp h)

/-- Cauchy's theorem produces a primitive cube root in the base field,
without fixing or computing its value. -/
theorem cubic_root [Fact p.Prime] : ∃ z : ZMod p, z^3=1 ∧ z≠1 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have dv : 3 ∣ Fintype.card (ZMod p)ˣ := (ZMod.card_units p).symm ▸ arithmetic.2
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3 dv
  have order : orderOf (u : ZMod p) = 3 := orderOf_units.trans hu
  exact ⟨u,order ▸ pow_orderOf_eq_one (u : ZMod p),
    fun he => (by decide : (1:ℕ)≠3) ((orderOf_eq_one_iff.mpr he).symm.trans order)⟩

/-- For the literal curve, the cofactor-one and point-order hypotheses imply
rotation stability. The conclusion is uniform in every Boolean ordinate
decision and credits the origin as correct in the full input distribution. -/
theorem literal_ordinate_probability_lt [Fact p.Prime] [Fact n.Prime]
    (G : curve.Point) (ord : addOrderOf G=n) (card : Nat.card curve.Point=n)
    (dec : Option (ZMod p) → Bool) :
    let h := hits (fun k : ZMod n => dec (ordinate curve (k.val • G)))
    ((h:ℝ)/((n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/n < 3/4+1/(2:ℝ)^58) := by
  have hn : n≠0 := (Fact.out : n.Prime).ne_zero
  letI : Finite curve.Point := Nat.finite_of_card_ne_zero (card ▸ hn)
  have top : AddSubgroup.zmultiples G = ⊤ :=
    (AddSubgroup.zmultiples G).eq_top_of_card_eq ((Nat.card_zmultiples G).trans (ord.trans card.symm))
  obtain ⟨z,hz,hprim⟩ := cubic_root
  have ht : (2 : ZMod p)≠0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by decide : 2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  apply standard_ordinate_probability_lt curve rfl rfl rfl rfl ht z hz hprim G ord _ dec
  rw [top]
  exact AddSubgroup.mem_top _

end OrbitSeven.StandardCubicModel
