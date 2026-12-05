import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Algebraic part of the pole-order obstruction, independent of elliptic curves. -/
namespace OrbitSeven

private theorem difference {K : Type*} [Field K] {s t a b x y : K}
    (hxy : x ≠ y) (hx : (s*x+t)*(a*x+b)=1) (hy : (s*y+t)*(a*y+b)=1) :
    s*a*(x+y)+(s*b+t*a)=0 := by
  apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hxy)
  calc
    (x-y)*(s*a*(x+y)+(s*b+t*a)) =
        (s*x+t)*(a*x+b) - (s*y+t)*(a*y+b) := by ring
    _ = 0 := by rw [hx, hy, sub_self]

theorem three_values_force_horizontal {K : Type*} [Field K] {s t a b x y z : K}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (s*x+t)*(a*x+b)=1) (hy : (s*y+t)*(a*y+b)=1)
    (hz : (s*z+t)*(a*z+b)=1) : s=0 := by
  have h₁ := difference hxy hx hy
  have h₂ := difference hxz hx hz
  have h₃ : (s*a)*(y-z)=0 := by linear_combination h₁ - h₂
  have hsa := (mul_eq_zero.mp h₃).resolve_right (sub_ne_zero.mpr hyz)
  by_contra hs
  have ha := (mul_eq_zero.mp hsa).resolve_left hs
  subst a
  have hsb : s*b=0 := by simpa using h₁
  have hb := (mul_eq_zero.mp hsb).resolve_left hs
  simp [hb] at hx

end OrbitSeven
