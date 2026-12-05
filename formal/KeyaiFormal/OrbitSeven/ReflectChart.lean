import KeyaiFormal.OrbitSeven.Overlap
import KeyaiFormal.OrbitSeven.PoleTest

/-! Negation on the Y=1 chart and preservation of the one-point pole filtration. -/
noncomputable section
namespace OrbitSeven.InfinityChart
open MvPolynomial
open scoped OrbitSeven.InfinityChart
variable {K : Type*} [Field K]

private abbrev awayRing {R : Type*} [CommRing R] (r : R) : CommRing (Localization.Away r) :=
  inferInstance
local instance (priority := high) (a b : K) : CommRing (Outside a b) := awayRing (param a b)
private abbrev awayNeg {R : Type*} [CommRing R] (r : R) : Neg (Localization.Away r) :=
  inferInstance
local instance (priority := high) (a b : K) : Neg (Outside a b) := awayNeg (param a b)

private def reflectPlane : Plane K →+* Plane K := eval₂Hom C (fun i => -X i)

private theorem reflectPlane_equation (a b : K) :
    reflectPlane (equation a b) = -equation a b := by
  simp only [reflectPlane,equation,map_sub,map_mul,map_one,map_add,map_pow,eval₂Hom_C,eval₂Hom_X']
  ring

private theorem const_reflect (p : Plane K) :
    constantCoeff (reflectPlane p) = constantCoeff p := by
  have h : (constantCoeff : Plane K →+* K).comp reflectPlane = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [reflectPlane]
    · intro i
      simp [reflectPlane]
  exact DFunLike.congr_fun h p

private def reflectChart (a b : K) : Chart a b →+* Chart a b :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp reflectPlane) (by
    change relation a b ≤ RingHom.ker _
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Ideal.Quotient.mk _ (reflectPlane (equation a b)) = 0
    rw [reflectPlane_equation, map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem origin_reflect (a b : K) (p : Chart a b) :
    origin a b (reflectChart a b p) = origin a b p := by
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective p
  exact const_reflect s

private theorem reflect_preimage (a b : K) :
    atO a b = (atO a b).comap (reflectChart a b) := by
  ext p
  change origin a b p = 0 ↔ origin a b (reflectChart a b p) = 0
  rw [origin_reflect]

def reflectGerm (a b : K) : Germ a b →+* Germ a b :=
  Localization.localRingHom _ _ (reflectChart a b) (reflect_preimage a b)

private theorem reflect_polynomial (a b : K) (p : Plane K) :
    reflectGerm a b (toGerm a b p) = toGerm a b (reflectPlane p) := by
  change Localization.localRingHom _ _ _ _
    (algebraMap (Chart a b) (Germ a b) (Ideal.Quotient.mk _ p)) = _
  rw [Localization.localRingHom_to_map]
  rfl

theorem reflectGerm_param (a b : K) :
    reflectGerm a b (param a b) = -param a b := by
  rw [param, reflect_polynomial]
  simp [reflectPlane]

private theorem reflectGerm_z (a b : K) :
    reflectGerm a b (zcoord a b) = -zcoord a b := by
  rw [zcoord, reflect_polynomial]
  simp [reflectPlane]

private theorem reflectGerm_coeff (a b c : K) :
    reflectGerm a b (toGerm a b (C c)) = toGerm a b (C c) := by
  rw [reflect_polynomial]
  simp [reflectPlane]

private theorem reflectGerm_factor (a b : K) :
    reflectGerm a b (factor a b) = factor a b := by
  unfold factor
  rw [map_sub,map_one,map_mul,reflectGerm_z,map_add,map_mul,map_mul,
    reflectGerm_coeff,reflectGerm_coeff,reflectGerm_param,reflectGerm_z]
  ring

private def liftNeg {R : Type*} [CommRing R] (t : R) (j : R →+* R) (h : j t = -t) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t (g := (algebraMap R (Localization.Away t)).comp j) (by
    rw [RingHom.comp_apply, h, map_neg]
    exact (IsLocalization.Away.algebraMap_isUnit t (S := Localization.Away t)).neg)

def reflectOutside (a b : K) : Outside a b →+* Outside a b :=
  liftNeg (param a b) (reflectGerm a b) (reflectGerm_param a b)

private theorem liftNeg_apply {R : Type*} [CommRing R] (t : R) (j : R →+* R) (h : j t = -t)
    (f : R) : liftNeg t j h (algebraMap R _ f) = algebraMap R _ (j f) := by
  unfold liftNeg
  rw [IsLocalization.Away.lift_eq]
  rfl

private theorem away_map_neg {R : Type*} [CommRing R] (t x : R) :
    algebraMap R (Localization.Away t) (-x) = -algebraMap R _ x := map_neg _ _

theorem reflectOutside_incl (a b : K) (f : Germ a b) :
    reflectOutside a b (incl a b f) = incl a b (reflectGerm a b f) := by
  exact liftNeg_apply _ _ _ _

theorem reflectOutside_coeff (a b c : K) :
    reflectOutside a b (coeffMap a b c) = coeffMap a b c := by
  change reflectOutside a b (incl a b (toGerm a b (C c))) = _
  rw [reflectOutside_incl, reflectGerm_coeff]
  rfl

private theorem reflectOutside_param (a b : K) : reflectOutside a b (T a b) = -T a b := by
  rw [T, reflectOutside_incl, reflectGerm_param]
  exact away_map_neg _ _

private theorem reflectOutside_factor (a b : K) : reflectOutside a b (U a b) = U a b := by
  rw [U, reflectOutside_incl, reflectGerm_factor]

private theorem reflectOutside_inverse (a b : K) : reflectOutside a b (V a b) = -V a b := by
  have h : T a b * V a b = 1 := IsLocalization.Away.mul_invSelf _
  have h' := congrArg (reflectOutside a b) h
  rw [map_mul,reflectOutside_param,map_one] at h'
  linear_combination -(reflectOutside a b (V a b)) * h - V a b * h'

theorem reflectOutside_x (a b : K) :
    reflectOutside a b (xAffine a b) = xAffine a b := by
  simp only [xAffine, map_mul, map_pow, reflectOutside_factor, reflectOutside_inverse, neg_sq]

theorem reflectOutside_y (a b : K) :
    reflectOutside a b (yAffine a b) = -yAffine a b := by
  simp only [yAffine, map_mul, map_pow, reflectOutside_factor, reflectOutside_inverse]
  ring

theorem reflectOutside_preserves_pole (a b : K) (d : ℕ) (f : Outside a b)
    (h : PoleTest.PoleAtMost (param a b) d f) :
    PoleTest.PoleAtMost (param a b) d (reflectOutside a b f) := by
  obtain ⟨g,hg⟩ := h
  change incl a b g = T a b ^ d * f at hg
  have hr := congrArg (reflectOutside a b) hg
  rw [reflectOutside_incl,map_mul,map_pow,reflectOutside_param] at hr
  refine ⟨(-1 : Germ a b)^d * reflectGerm a b g, ?_⟩
  change incl a b _ = T a b ^ d * reflectOutside a b f
  rw [map_mul,map_pow,away_map_neg,map_one,hr]
  rw [← mul_assoc, ← mul_pow]
  simp

end OrbitSeven.InfinityChart
