import KeyaiFormal.OrbitSeven.InfinityChart
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

namespace OrbitSeven.InfinityChart

open MvPolynomial
variable {K : Type*} [Field K]

private theorem parameter_ndvd_equation (a b : K) : ¬ X false ∣ equation a b := by
  let ev : Plane K →+* Polynomial K :=
    eval₂Hom Polynomial.C (fun i => if i then Polynomial.X else 0)
  rintro ⟨h, hh⟩
  have hv := congrArg ev hh
  simp only [ev, equation, map_sub, map_add, map_mul, map_pow, map_one, eval₂Hom_C,
    eval₂Hom_X', Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, zero_mul,
    zero_pow (by decide : 3 ≠ 0), sub_zero] at hv
  have hpoly : Polynomial.X - Polynomial.C b * Polynomial.X ^ 3 = 0 := by
    calc
      _ = Polynomial.X * (1 - Polynomial.X * (Polynomial.C b * Polynomial.X)) := by ring
      _ = 0 := hv
  have hc := congrArg (fun f : Polynomial K => f.coeff 1) hpoly
  simp at hc

/-- The parameter is a non-zero-divisor even without assuming global smoothness. -/
theorem parameter_regular (a b : K) : param a b ∈ nonZeroDivisors (Germ a b) := by
  apply IsLocalization.nonZeroDivisors_le_comap (atO a b).primeCompl (Germ a b)
  apply mem_nonZeroDivisors_iff_left.mpr
  intro h hf
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective h
  change Ideal.Quotient.mk _ (X false) * Ideal.Quotient.mk _ p = 0 at hf
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hf
  obtain ⟨k, hk⟩ := hf
  have hdiv : X false ∣ equation a b * k := ⟨p, hk.symm⟩
  obtain ⟨v, rfl⟩ := ((X_prime (R := K) (i := false)).dvd_mul.mp hdiv).resolve_left
    (parameter_ndvd_equation a b)
  have heq : p = equation a b * v :=
    mul_left_cancel₀ (X_ne_zero false) (hk.trans (by ring))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨v, heq⟩)

end OrbitSeven.InfinityChart
