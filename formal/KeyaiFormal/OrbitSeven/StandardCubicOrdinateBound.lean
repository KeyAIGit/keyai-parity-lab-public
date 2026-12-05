import KeyaiFormal.OrbitSeven.CubicOrdinateAgreement
import KeyaiFormal.OrbitSeven.CubicProbabilityParameters

open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven.CubicOrbitAgreement
open StandardOrder

/-- A bound for every ordinate-only decision at the stated numerical subgroup
order. Exact order, primality and preservation by the given rotation remain
explicit geometric and arithmetic hypotheses. -/
theorem standard_ordinate_probability_lt {K : Type*} [Field K] [DecidableEq K]
    (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)
    (two : (2:K) ≠ 0) (z : K) (hz : z^3=1) (hprim : z≠1)
    (G : W.Point) [Fact StandardOrder.n.Prime] (ord : addOrderOf G=StandardOrder.n)
    (stable : cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G)
    (dec : Option K → Bool) :
    let h := hits (fun k : ZMod n => dec (ordinate W (k.val • G)))
    ((h:ℝ)/((n:ℝ)-1) < 3/4+1/(2:ℝ)^58) ∧
      (((h:ℝ)+1)/n < 3/4+1/(2:ℝ)^58) := by
  let B := CubicProbabilityParameters.B
  have hb : 1 ≤ B := CubicProbabilityParameters.integer_bounds.2.1
  have hsz := CubicProbabilityParameters.integer_bounds.2.2
  have hn : (1:ℝ)<n := by exact_mod_cast CubicProbabilityParameters.integer_bounds.1
  have hnn : 0<(n:ℝ)-1 := by linarith
  have hlog : 0 ≤ 3+Real.log (2*(B:ℝ)+1) := by
    have : 1 ≤ 2*(B:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) B]
    linarith [Real.log_nonneg this]
  let η := Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2/(B:ℝ))
  have hη : η/4 < 1/(2:ℝ)^58 := by
    dsimp only [η]
    rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hlog,div_div, mul_comm (Real.sqrt _)]
    exact CubicProbabilityParameters.probability_factor_lt
  have hηle : η≤1 := by
    have : 1/(2:ℝ)^58 < 1/4 := by norm_num
    linarith
  have corr : ((n:ℝ)*η-1)/(4*((n:ℝ)-1)) ≤ η/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨hp,hf⟩ := ordinate_probability_le W h₁ h₂ h₃ h₄ two z hz hprim G
    (by decide : n≠2) ord stable dec B hb hsz
  exact ⟨hp.trans_lt (add_lt_add_right (corr.trans_lt hη) _),
    hf.trans_lt (add_lt_add_right hη _)⟩

end OrbitSeven.CubicOrbitAgreement
