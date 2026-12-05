import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-! Exceptional horizontal triples on the short model y²=x³+b. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
variable (W : Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

omit [DecidableEq K] in
private theorem tangent_criterion {x y z b : K} (hy : y ≠ 0)
    (hz : z^2+z+1=0) (hE : y^2=x^3+b) :
    ((3*x^2/(2*y))^2-x-x=z*x ∧ -(3*x^2/(2*y)*(z*x-x)+y)=y) ↔
        (1+3*z)*x^3 = -4*b := by
  constructor
  · rintro ⟨_,h⟩
    field_simp [hy] at h
    linear_combination -h - 4*hE
  · intro hc
    have ht : 3*(1-z)*x^3=4*y^2 := by linear_combination -hc - 4*hE
    have hx : (3*x^2)^2 = (z+2)*x*(2*y)^2 := by
      calc
        _ = (z+2)*x*(3*(1-z)*x^3) := by linear_combination 3*x^4*hz
        _ = _ := by rw [ht]; ring
    constructor
    · field_simp [hy]
      linear_combination hx
    · field_simp [hy]
      linear_combination ht

include h₁ h₂ h₃ h₄ in
/-- Doubling is the order-three rotation (zx,y) precisely on an explicit cubic locus. -/
theorem cm_double_iff {x y z : K} (hz : z^2+z+1=0) (hy : y ≠ 0)
    (P : W.Nonsingular x y) (Q : W.Nonsingular (z*x) y) :
    (2:ℕ) • (Point.some x y P : W.Point) = Point.some (z*x) y Q ↔
      (1+3*z)*x^3 = -4*W.a₆ := by
  have hE : y^2=x^3+W.a₆ := by simpa [equation_iff,h₁,h₂,h₃,h₄] using P.1
  have hneg : y ≠ W.negY x y := by
    rw [negY,h₁,h₃]; simp only [zero_mul,sub_zero]; intro hh
    exact hy (by linear_combination hh / 2)
  rw [two_nsmul,Point.add_self_of_Y_ne hneg,Point.some.injEq]
  have hs : W.slope x x y y = 3*x^2/(2*y) := by
    rw [slope_of_Y_ne rfl hneg]
    simp [negY,h₁,h₂,h₃,h₄,two_mul]
  simp only [hs,addY,negY,negAddY,addX,h₁,h₂,h₃,zero_mul,add_zero,sub_zero]
  rw [← tangent_criterion hy hz hE]
  constructor <;> rintro ⟨hx,hh⟩ <;> exact ⟨hx, by simpa only [hx] using hh⟩

omit [DecidableEq K] in
theorem cm_witness_nonzero {x y z b : K} (hz : z^2+z+1=0) (hb : b ≠ 0)
    (hE : y^2=x^3+b) (hc : (1+3*z)*x^3 = -4*b) : x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · rintro rfl
    simp [hb] at hc
  · rintro rfl
    have hprod : (3:K)*(1-z)*b=0 := by linear_combination hc + (1+3*z)*hE
    have hz' : z ≠ 1 := by rintro rfl; norm_num at hz
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hz'.symm)) hb) hprod

include h₁ h₂ h₃ h₄ in
omit [DecidableEq K] in
private theorem cm_nonsingular {x y : K} (hy : y ≠ 0) (hE : y^2=x^3+W.a₆) :
    W.Nonsingular x y := by
  rw [nonsingular_iff',equation_iff]
  refine ⟨by simpa [h₁,h₂,h₃,h₄] using hE, Or.inr ?_⟩
  simpa [h₁,h₃] using mul_ne_zero (by norm_num : (2:K) ≠ 0) hy

include h₁ h₂ h₃ h₄ in
/-- Every coordinate witness gives an actual orbit of order seven under the
curve group law. The successive doubles rotate x while preserving y. -/
theorem cm_point_orbit {x y z : K} (hz : z^2+z+1=0) (hb : W.a₆ ≠ 0)
    (hE : y^2=x^3+W.a₆) (hc : (1+3*z)*x^3 = -4*W.a₆) :
    ∃ (p : W.Nonsingular x y) (q : W.Nonsingular (z*x) y) (r : W.Nonsingular (z^2*x) y),
      addOrderOf (Point.some x y p : W.Point) = 7 ∧
      (2:ℕ) • (.some x y p : W.Point) = .some (z*x) y q ∧
      (4:ℕ) • (.some x y p : W.Point) = .some (z^2*x) y r := by
  have hy := (cm_witness_nonzero hz hb hE hc).2
  have hz3 : z^3=1 := by linear_combination (z-1)*hz
  have hrot (u:K) : (z*u)^3=u^3 := by rw [mul_pow,hz3,one_mul]
  have hrot2 : (z^2*x)^3=x^3 := by
    calc
      _ = (z*(z*x))^3 := by ring
      _ = _ := by rw [hrot,hrot]
  let p := cm_nonsingular W h₁ h₂ h₃ h₄ hy hE
  let q := cm_nonsingular W h₁ h₂ h₃ h₄ (x := z*x) hy (by rwa [hrot])
  let r := cm_nonsingular W h₁ h₂ h₃ h₄ (x := z^2*x) hy (by rwa [hrot2])
  have dbl (u : K) (pf : W.Nonsingular u y) (qf : W.Nonsingular (z*u) y)
      (h : (1+3*z)*u^3 = -4*W.a₆) :
      (2:ℕ) • (.some u y pf : W.Point) = .some (z*u) y qf :=
    (cm_double_iff W h₁ h₂ h₃ h₄ hz hy pf qf).mpr h
  have D₁ := dbl x p q hc
  have D₂ : (2:ℕ) • (.some (z*x) y q : W.Point) = .some (z^2*x) y r := by
    have hz2 : z*(z*x) = z^2*x := by ring
    simpa only [hz2] using dbl (z*x) q (by simpa only [hz2] using r) (by rwa [hrot])
  have D₄ : (2:ℕ) • (.some (z^2*x) y r : W.Point) = .some x y p := by
    have hz1 : z*(z^2*x)=x := by calc
      _ = z^3*x := by ring
      _ = _ := by rw [hz3,one_mul]
    simpa only [hz1] using dbl (z^2*x) r (by simpa only [hz1] using p) (by rwa [hrot2])
  let P : W.Point := .some x y p
  have hfour : 4 • P = .some (z^2*x) y r := by
    change (2*2:ℕ) • P = _
    rw [mul_smul]
    exact (congrArg ((2:ℕ) • ·) D₁).trans D₂
  have hseven : 7 • P = 0 := by
    have h : 8 • P = P := by
      change (2*4:ℕ) • P = P
      rw [mul_smul,hfour]; exact D₄
    change (7:ℕ) • P = 0
    exact add_right_cancel (b := P) (by simpa only [← succ_nsmul,zero_add] using h)
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨p,q,r,addOrderOf_eq_prime hseven (Point.some_ne_zero p),D₁,hfour⟩

omit [DecidableEq K] in
/-- The coordinate conditions have a solution for each root of z²+z+1 over
an algebraically closed characteristic-zero field. -/
theorem cm_witness_exists [IsAlgClosed K] {b z : K} (hz : z^2+z+1=0) :
    ∃ x y : K, y^2=x^3+b ∧ (1+3*z)*x^3 = -4*b := by
  have hden : 1+3*z ≠ 0 := by
    intro h
    have h' : (7:K)=0 := by linear_combination 9*hz - (3*z+2)*h
    norm_num at h'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((-4*b)/(1+3*z)) (show 0 < 3 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^3+b) (show 0 < 2 by decide)
  exact ⟨x,y,hy,by rw [hx]; field_simp⟩

end OrbitSeven
