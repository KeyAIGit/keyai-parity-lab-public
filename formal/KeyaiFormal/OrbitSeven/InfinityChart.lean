import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-! The affine chart Y=1 of Y²Z=X³+aXZ²+bZ³ at O=[0:1:0]. -/
namespace OrbitSeven.InfinityChart

open MvPolynomial

variable {K : Type*} [Field K]
abbrev Plane (K : Type*) [Field K] := MvPolynomial Bool K

noncomputable def equation (a b : K) : Plane K :=
  X true * (1 - X true * (C a * X false + C b * X true)) - X false ^ 3

noncomputable abbrev relation (a b : K) := Ideal.span ({equation a b} : Set (Plane K))
abbrev Chart (a b : K) := Plane K ⧸ relation a b

private theorem vanishes (a b : K) :
    relation a b ≤ RingHom.ker (constantCoeff : Plane K →+* K) := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change constantCoeff (equation a b) = 0
  simp [equation]

noncomputable def origin (a b : K) : Chart a b →+* K :=
  Ideal.Quotient.lift _ constantCoeff (vanishes a b)

noncomputable abbrev atO (a b : K) := RingHom.ker (origin a b)
instance (a b : K) : (atO a b).IsPrime := RingHom.ker_isPrime _
abbrev Germ (a b : K) := Localization.AtPrime (atO a b)

noncomputable abbrev toGerm (a b : K) : Plane K →+* Germ a b :=
  (algebraMap (Chart a b) (Germ a b)).comp (Ideal.Quotient.mk _)

noncomputable abbrev param (a b : K) : Germ a b := toGerm a b (X false)
noncomputable abbrev zcoord (a b : K) : Germ a b := toGerm a b (X true)

private theorem ker_constants :
    RingHom.ker (constantCoeff : Plane K →+* K) = idealOfVars Bool K := by
  ext p
  rw [RingHom.mem_ker, ← pow_one (idealOfVars Bool K), mem_pow_idealOfVars_iff']
  constructor
  · intro h m hm
    have h₀ : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (Nat.lt_one_iff.mp hm)
    subst m
    exact h
  · intro h
    exact h 0 (by simp)

private theorem maxIdeal_pair (a b : K) :
    IsLocalRing.maximalIdeal (Germ a b) = Ideal.span {param a b, zcoord a b} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := atO a b)]
  change Ideal.map _ (RingHom.ker (Ideal.Quotient.lift _ _ (vanishes a b))) = _
  rw [Ideal.ker_quotient_lift, ker_constants, Ideal.map_map, idealOfVars,
    Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | h)
    · exact ⟨X false, ⟨false, rfl⟩, rfl⟩
    · obtain rfl : x = zcoord a b := h
      exact ⟨X true, ⟨true, rfl⟩, rfl⟩

noncomputable abbrev factor (a b : K) : Germ a b :=
  1 - zcoord a b * (toGerm a b (C a) * param a b + toGerm a b (C b) * zcoord a b)

theorem factor_isUnit (a b : K) : IsUnit (factor a b) := by
  unfold factor
  apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (R := Germ a b) _
  change _ ∈ IsLocalRing.maximalIdeal (Germ a b)
  apply Ideal.mul_mem_right
  rw [maxIdeal_pair]
  exact Ideal.subset_span (by simp)

theorem parameter_equation (a b : K) :
    zcoord a b * factor a b = param a b ^ 3 := by
  apply sub_eq_zero.mp
  have h : (Ideal.Quotient.mk (relation a b)) (equation a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have h' : toGerm a b (equation a b) = 0 := by
    simp [toGerm, RingHom.comp_apply, h]
  simpa only [equation, map_sub, map_pow, map_mul, map_one, map_add] using h'

theorem z_associated_cube (a b : K) : Associated (zcoord a b) (param a b ^ 3) := by
  rw [← parameter_equation]
  exact associated_mul_unit_right _ _ (factor_isUnit a b)

theorem maximalIdeal_generated_by_parameter (a b : K) :
    IsLocalRing.maximalIdeal (Germ a b) = Ideal.span {param a b} := by
  rw [maxIdeal_pair]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro x (rfl | h)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · obtain rfl : x = zcoord a b := h
      apply Ideal.mem_span_singleton.mpr
      exact (dvd_pow_self _ (by decide : 3 ≠ 0)).trans (z_associated_cube a b).symm.dvd
  · exact Ideal.span_mono (by simp)

/-- The numerator after clearing the exact parameter weight from y*q(x). -/
noncomputable def normalized (a b : K) (q : Polynomial K) : Germ a b :=
  factor a b * ∑ i ∈ Finset.range (q.natDegree + 1),
    toGerm a b (C (q.coeff i)) * factor a b ^ i * param a b ^ (2*(q.natDegree-i))

theorem normalized_isUnit (a b : K) {q : Polynomial K} (hq : q ≠ 0) :
    IsUnit (normalized a b q) := by
  let res := IsLocalRing.residue (Germ a b)
  have ht : res (param a b) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    rw [maximalIdeal_generated_by_parameter]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hU : res (factor a b) ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (factor_isUnit a b)
  have hcoeff : res (toGerm a b (C (q.coeff q.natDegree))) ≠ 0 := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    exact ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)).map C).map _
  apply (IsLocalRing.residue_ne_zero_iff_isUnit (normalized a b q)).mp
  change res (normalized a b q) ≠ 0
  rw [normalized, map_mul, map_sum]
  apply mul_ne_zero hU
  rw [Finset.sum_range_succ]
  have hsmall : ∀ i ∈ Finset.range q.natDegree,
      res (toGerm a b (C (q.coeff i)) * factor a b ^ i *
        param a b ^ (2*(q.natDegree-i))) = 0 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hpos : 2*(q.natDegree-i) ≠ 0 := by omega
    simp [map_mul, ht, hpos]
  rw [Finset.sum_eq_zero hsmall, zero_add]
  simpa using mul_ne_zero hcoeff (pow_ne_zero q.natDegree hU)

/-- The identity uses no division: any ring in which x,y are affine coordinates on
the overlap may be used. Inverting the parameter yields these coordinates canonically. -/
theorem normalized_identity {S : Type*} [CommRing S] (a b : K) (q : Polynomial K)
    (φ : Germ a b →+* S) (x y : S)
    (hx : φ (param a b) ^ 2 * x = φ (factor a b))
    (hy : φ (param a b) ^ 3 * y = φ (factor a b)) :
    φ (param a b) ^ (3+2*q.natDegree) * y *
      q.eval₂ ((φ.comp (toGerm a b)).comp C) x = φ (normalized a b q) := by
  let T := φ (param a b)
  let U := φ (factor a b)
  let κ := (φ.comp (toGerm a b)).comp C
  change T^2*x = U at hx
  change T^3*y = U at hy
  rw [normalized, map_mul, map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ q.natDegree := by simpa using (Finset.mem_range.mp hi)
  have he : 3+2*q.natDegree = 3+2*i+2*(q.natDegree-i) := by omega
  simp only [map_mul, map_pow]
  change T^(3+2*q.natDegree)*y*(κ (q.coeff i)*x^i) =
    U * (κ (q.coeff i)*U^i*T^(2*(q.natDegree-i)))
  rw [he]
  calc
    _ = (T^3*y) * (κ (q.coeff i)*(T^2*x)^i*T^(2*(q.natDegree-i))) := by
      rw [mul_pow, pow_add, pow_add, ← pow_mul]
      ring
    _ = _ := by rw [hx, hy]

end OrbitSeven.InfinityChart
