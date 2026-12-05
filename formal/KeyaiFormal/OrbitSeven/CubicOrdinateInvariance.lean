import KeyaiFormal.OrbitSeven.RotationCriterion
import KeyaiFormal.OrbitSeven.OrbitLabels
import Mathlib.Data.ZMod.Basic

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.CubicOrdinate
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)

/-- The cubic rotation fixes the ordinate, including its absent value at O. -/
theorem invariant (z : K) (hz : z^3=1) (P : W.Point) :
    ordinate W (cubeRotation W h₁ h₂ h₃ h₄ z hz P) = ordinate W P := by
  cases P <;> rfl

/-- Canonical representatives in the scalar ring give the same group
action after reduction modulo the order. -/
theorem scalar_invariant (z : K) (hz : z^3=1) (G : W.Point) {n : ℕ} [NeZero n]
    (ord : addOrderOf G=n) (lam : ZMod n)
    (eigen : cubeRotation W h₁ h₂ h₃ h₄ z hz G=lam.val • G) (k : ZMod n) :
    ordinate W ((lam*k).val • G) = ordinate W (k.val • G) := by
  have act : cubeRotation W h₁ h₂ h₃ h₄ z hz (k.val • G)=(lam*k).val • G := by
    rw [map_nsmul,eigen,smul_smul,nsmul_inj_mod,ord,ZMod.val_mul,Nat.mod_mod,Nat.mul_comm]
  rw [←act,invariant]

/-- A primitive rotation has zero trace on a smooth short model in
characteristic other than two. The fixed abscissa case uses the tangent. -/
theorem trace_of_two_ne_zero (two : (2:K)≠0) (z : K) (hz : z^3=1) (hprim : z≠1) (P : W.Point) :
    P + cubeRotation W h₁ h₂ h₃ h₄ z hz P +
      cubeRotation W h₁ h₂ h₃ h₄ z hz (cubeRotation W h₁ h₂ h₃ h₄ z hz P)=0 := by
  have quad : z^2+z+1=0 := (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination hz)).resolve_left (sub_ne_zero.mpr hprim)
  rcases P with _ | ⟨x,y,p⟩
  · rfl
  · rw [cubeRotation_some,cubeRotation_some]
    have fixed_x (hx : x=z*x) : x=0 :=
      (mul_eq_zero.mp (show (z-1)*x=0 by linear_combination -hx)).resolve_left (sub_ne_zero.mpr hprim)
    have nv : ¬ (x=z*x ∧ y=W.negY (z*x) y) := by
      rintro ⟨hx,hy⟩
      have hY : y= -y := by simpa [negY,h₁,h₃] using hy
      have y0 : y=0 := (mul_eq_zero.mp (show (2:K)*y=0 by linear_combination hY)).resolve_left two
      have ns := (W.nonsingular_iff' x y).mp p
      simp [fixed_x hx,y0,h₁,h₂,h₃,h₄] at ns
    have slope : W.slope x (z*x) y y=0 := by
      by_cases hx : x=z*x
      · rw [slope_of_Y_ne hx (fun hy => nv ⟨hx,hy⟩)]
        simp [fixed_x hx,h₁,h₂,h₃,h₄]
      · rw [slope_of_X_ne hx,sub_self,zero_div]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [Point.add_some nv,Point.neg_some,Point.some.injEq]
    simp only [slope,addX,addY,negAddY,negY,h₁,h₂,h₃,zero_mul,zero_pow (by decide : 2≠0),
      zero_add,add_zero,sub_zero]
    exact ⟨by linear_combination -x*quad,trivial⟩

/-- If the rotated generator lies in its finite cyclic subgroup, there
exists a canonical scalar action with the Eisenstein relation. This makes no
choice of numerical generator, coordinate root, subgroup, or eigenvalue. -/
theorem scalar_of_stable (two : (2:K)≠0) (z : K) (hz : z^3=1) (hprim : z≠1)
    (G : W.Point) {n : ℕ} [NeZero n] (ord : addOrderOf G=n)
    (stable : cubeRotation W h₁ h₂ h₃ h₄ z hz G ∈ AddSubgroup.zmultiples G) :
    ∃ lam : ZMod n, cubeRotation W h₁ h₂ h₃ h₄ z hz G=lam.val • G ∧
      lam^2+lam+1=0 ∧ ∀ k : ZMod n, ordinate W ((lam*k).val • G)=ordinate W (k.val • G) := by
  have fo : IsOfFinAddOrder G := addOrderOf_pos_iff.mp (ord ▸ Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp (fo.mem_zmultiples_iff_mem_range_addOrderOf.mp stable)
  have small : q<n := ord ▸ Finset.mem_range.mp hq
  let lam := (q : ZMod n)
  have val : lam.val=q := ZMod.val_natCast_of_lt small
  have eg : cubeRotation W h₁ h₂ h₃ h₄ z hz G = lam.val • G := val ▸ eq.symm
  have trace := trace_of_two_ne_zero W h₁ h₂ h₃ h₄ two z hz hprim G
  rw [eq.symm,map_nsmul,eq.symm,smul_smul] at trace
  have van : (1+q+q*q) • G=0 := by simpa only [add_nsmul,one_nsmul] using trace
  have scalarZero := (ZMod.natCast_eq_zero_iff _ n).mpr (ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr van)
  have hl : lam^2+lam+1=0 := by
    dsimp only [lam]
    push_cast at scalarZero
    linear_combination scalarZero
  exact ⟨lam,eg,hl,scalar_invariant W h₁ h₂ h₃ h₄ z hz G ord lam eg⟩

end OrbitSeven.CubicOrdinate
