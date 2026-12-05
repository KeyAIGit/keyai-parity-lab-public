import KeyaiFormal.OrbitSeven.OddProjection
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven

variable {K ι : Type*} [Field K] [DecidableEq ι] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Finite labelled pairs with opposite prescribed values at opposite points. -/
def PairedSeparator (s : Finset ι) {x y : ι → K} (p : ∀ i, W.Equation (x i) (y i))
    (a : ι → K) (d : ℕ) : Prop :=
  ∃ f : W.CoordinateRing, HasPoleAtMost W h₁ h₂ h₃ f d ∧ ∀ i ∈ s,
    evalPoint W (p i) f = a i ∧ evalPoint W (oppositeEquation W h₁ h₃ (p i)) f = -a i

/-- A zero interpolation polynomial admits pole bound zero. -/
def interpolationPole [DecidableEq K] (q : K[X]) : ℕ := if q = 0 then 0 else 3 + 2*q.natDegree

private theorem eval_odd_multiple {x y : K} (p : W.Equation x y) (q : K[X]) :
    evalPoint W p (q • CoordinateRing.mk W Y) = q.eval x * y := by
  rw [CoordinateRing.smul,map_mul,evalPoint,AdjoinRoot.evalEval_mk,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

/-- The interpolant of least degree gives the exact pole threshold, even among
    all affine-regular functions. No cardinality or genericity hypothesis is
    imposed on the labels; empty sets and all-zero labels have threshold zero. -/
theorem paired_interpolation_exact [DecidableEq K] [CharZero K]
    (s : Finset ι) (x y a : ι → K) (p : ∀ i, W.Equation (x i) (y i))
    (hx : Set.InjOn x s) (hy : ∀ i ∈ s, y i ≠ 0) (d : ℕ) :
    PairedSeparator W h₁ h₂ h₃ s p a d ↔
      interpolationPole (Lagrange.interpolate s x (fun i => a i / y i)) ≤ d := by
  let q := Lagrange.interpolate s x (fun i => a i / y i)
  change _ ↔ interpolationPole q ≤ d
  have values (i : ι) (hi : i ∈ s) : q.eval (x i) * y i = a i := by
    rw [show q.eval (x i) = a i / y i from Lagrange.eval_interpolate_at_node _ hx hi,
      div_mul_cancel₀ _ (hy i hi)]
  constructor
  · rintro ⟨f,hf,hval⟩
    by_cases hq : q = 0
    · simp [interpolationPole,hq]
    obtain ⟨B,hB⟩ := (odd_iff_pure_ordinate W h₁ h₃ _).mp (oddPart_is_odd W h₁ h₃ f)
    have hv (i : ι) (hi : i ∈ s) : B.eval (x i) = a i / y i := by
      apply (eq_div_iff (hy i hi)).mpr
      rw [← eval_odd_multiple W (p i), ← hB, evalPoint_oddPart,
        (hval i hi).1, (hval i hi).2]
      ring
    have least : q.natDegree ≤ B.natDegree := by
      by_contra! small
      have qlt := Lagrange.degree_interpolate_lt (fun i => a i / y i) hx
      change q.degree < _ at qlt
      rw [degree_eq_natDegree hq] at qlt
      have deg : B.degree < (s.card : WithBot ℕ) := by
        exact lt_trans (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast small)) qlt
      have same : B = q := Lagrange.eq_interpolate_of_eval_eq _ hx deg hv
      exact (Nat.lt_irrefl _) (same ▸ small)
    have bn : B ≠ 0 := by
      intro hb
      have ha (i : ι) (hi : i ∈ s) : a i / y i = 0 := by simpa [hb] using (hv i hi).symm
      apply hq
      have he := Lagrange.interpolate_eq_of_values_eq_on (s:=s) (v:=x)
        (r:=fun i => a i / y i) (r':=0) ha
      simpa [q] using he
    have bd := oddPart_pole_bound W h₁ h₂ h₃ f d hf
    rw [hB,poleBound_pure_iff W h₁ h₂ h₃ bn] at bd
    simp [interpolationPole,hq]
    omega
  · intro hd
    refine ⟨q • CoordinateRing.mk W Y, ?_, ?_⟩
    · by_cases hq : q = 0
      · rw [hq,zero_smul,HasPoleAtMost,map_zero]
        exact PoleTest.poleAtMost_zero _ _
      · exact (poleBound_pure_iff W h₁ h₂ h₃ hq d).mpr (by simpa [interpolationPole,hq] using hd)
    · intro i hi
      exact ⟨(eval_odd_multiple W (p i) q).trans (values i hi),by
        rw [eval_odd_multiple,mul_neg,values i hi]⟩

end OrbitSeven
