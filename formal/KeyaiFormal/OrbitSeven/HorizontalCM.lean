import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Tactic.LinearCombination

/-! Horizontal triples traversed by successive doublings force j=0 in characteristic zero. -/
open WeierstrassCurve
namespace OrbitSeven

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable (W : Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

include h₁ h₂ h₃ in
omit [CharZero K] in
private theorem horizontal_tangent {x x' t : K}
    (p : W.Nonsingular x t) (p' : W.Nonsingular x' t)
    (hd : Affine.Point.some x t p + .some x t p = .some x' t p') :
    (3*x^2+W.a₄)*(x-x') = 4*t^2 := by
  have hy : t ≠ W.negY x t := by
    intro e
    have he := Affine.Point.add_self_of_Y_eq (h₁ := p) e
    rw [hd] at he
    cases he
  obtain ⟨hx,ht⟩ := Affine.Point.some.inj
    ((Affine.Point.add_self_of_Y_ne (h₁ := p) hy).symm.trans hd)
  let m := W.slope x x t t
  have hs := (eq_div_iff (sub_ne_zero.mpr hy)).mp (Affine.slope_of_Y_ne rfl hy)
  have hs' : m*(2*t) = 3*x^2+W.a₄ := by
    simpa [m,Affine.negY,h₁,h₂,h₃,two_mul] using hs
  unfold Affine.addY Affine.negAddY at ht
  rw [hx] at ht
  have ht' : m*(x-x') = 2*t := by
    simp only [Affine.negY,h₁,h₃,zero_mul,sub_zero] at ht
    dsimp only [m]
    linear_combination ht
  calc
    _ = (m*(2*t))*(x-x') := by rw [hs']
    _ = (2*t)*(m*(x-x')) := by ring
    _ = _ := by rw [ht']; ring

omit [CharZero K] [DecidableEq K] in
private theorem cubic_pair {A B x y t : K}
    (hxy : x ≠ y) (hx : t^2=x^3+A*x+B) (hy : t^2=y^3+A*y+B) :
    x^2+x*y+y^2+A = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxy)
  calc
    (x-y)*(x^2+x*y+y^2+A) = (x^3+A*x+B)-(y^3+A*y+B) := by ring
    _ = 0 := by rw [← hx, ← hy, sub_self]

omit [DecidableEq K] in
private theorem horizontal_algebra {A B x y z t : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : t^2=x^3+A*x+B) (hy : t^2=y^3+A*y+B) (hz : t^2=z^3+A*z+B)
    (ht₀ : (3*x^2+A)*(x-y)=4*t^2) (ht₁ : (3*y^2+A)*(y-z)=4*t^2) :
    A=0 := by
  have cxy := cubic_pair hxy hx hy
  have cxz := cubic_pair hxz hx hz
  have hsum : x+y+z=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hyz)
    calc
      (y-z)*(x+y+z) = (x^2+x*y+y^2+A)-(x^2+x*z+z^2+A) := by ring
      _ = 0 := by rw [cxy,cxz,sub_self]
  have hz' : z = -(x+y) := by linear_combination hsum
  have hA : A = -(x^2+x*y+y^2) := by linear_combination cxy
  rw [hA] at ht₀
  rw [hA,hz'] at ht₁
  have hprod : (3*(x-y))*(x^2+x*y+y^2)=0 := by linear_combination ht₀ - ht₁
  have hquad := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hxy))
  rw [hA,hquad,neg_zero]

include h₁ h₂ h₃ in
/-- In a horizontal triple of distinct points, two successive actual group doublings
    force the linear coefficient of the short Weierstrass cubic to vanish. -/
theorem horizontal_doublings_a4 {x y z t : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : W.Nonsingular x t) (q : W.Nonsingular y t) (r : W.Nonsingular z t)
    (hd₀ : Affine.Point.some x t p + .some x t p = .some y t q)
    (hd₁ : Affine.Point.some y t q + .some y t q = .some z t r) : W.a₄=0 := by
  have curve {u : K} (h : W.Nonsingular u t) : t^2=u^3+W.a₄*u+W.a₆ := by
    simpa [h₁,h₂,h₃] using (W.equation_iff u t).mp h.left
  exact horizontal_algebra hxy hxz hyz (curve p) (curve q) (curve r)
    (horizontal_tangent W h₁ h₂ h₃ p q hd₀) (horizontal_tangent W h₁ h₂ h₃ q r hd₁)

include h₁ h₂ h₃ in
theorem horizontal_doublings_j [W.IsElliptic] {x y z t : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : W.Nonsingular x t) (q : W.Nonsingular y t) (r : W.Nonsingular z t)
    (hd₀ : Affine.Point.some x t p + .some x t p = .some y t q)
    (hd₁ : Affine.Point.some y t q + .some y t q = .some z t r) : W.j=0 := by
  letI : W.IsShortNF := ⟨h₁,h₂,h₃⟩
  have ha := horizontal_doublings_a4 W h₁ h₂ h₃ hxy hxz hyz p q r hd₀ hd₁
  exact W.j_eq_zero (by rw [W.c₄_of_isShortNF,ha,mul_zero])

end OrbitSeven
