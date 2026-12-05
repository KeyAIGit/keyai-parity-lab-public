import KeyaiFormal.OrbitSeven.CubicOrbitAgreement
import KeyaiFormal.OrbitSeven.CubicOrdinateInvariance

/-! A common scalar action for the ordinate gives an agreement bound
uniform over all ordinate decisions. -/
open WeierstrassCurve WeierstrassCurve.Affine

namespace OrbitSeven.CubicOrbitAgreement

/-- If the subgroup is stable under a primitive cubic rotation, every
Boolean decision based only on the ordinate satisfies both the punctured
and full-domain agreement bounds. The origin may always count as correct. -/
theorem ordinate_probability_le {K : Type*} [Field K] [DecidableEq K]
    (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)
    (two : (2:K) ≠ 0) (z : K) (hz : z^3=1) (hprim : z≠1)
    (G : W.Point) {n : ℕ} [Fact n.Prime] (hn : n≠2) (ord : addOrderOf G=n)
    (stable : cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G)
    (dec : Option K → Bool) (B : ℕ) (hB : 1≤B) (hs : 3*(2*B+1)^2<n) :
    let h := hits (fun k : ZMod n => dec (ordinate W (k.val • G)))
    let η := Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ))
    ((h:ℝ)/(n-1 : ℝ) ≤ 3/4+((n:ℝ)*η-1)/(4*(n-1:ℝ))) ∧
      (((h:ℝ)+1)/n ≤ 3/4+η/4) := by
  obtain ⟨lam, _, hl, rot⟩ :=
    CubicOrdinate.scalar_of_stable W h₁ h₂ h₃ h₄ two z hz hprim G ord stable
  let ans (k : ZMod n) := dec (ordinate W (k.val • G))
  have inv (k : ZMod n) : ans (lam*k)=ans k := congrArg dec (rot k)
  exact ⟨probability_le n hn lam hl ans inv B hB hs, full_probability_le n hn lam hl ans inv B hB hs⟩

end OrbitSeven.CubicOrbitAgreement
