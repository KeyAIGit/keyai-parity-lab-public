import KeyaiFormal.StatementsSignWeights

/-!
# Sign weights on walks

An abstract form of the ParityLab observation that sign changes on
successive edges cancel at internal vertices. The statements apply to
arbitrary vertex and input types. This module was formalized for this
edition.
-/

namespace KeyaiFormal.SignWeights

variable {V : Type*}

/-- Every intermediate vertex has even multiplicity in the product. -/
theorem endpointWeight (s : V → ℤ) (hs : ∀ v, s v * s v = 1)
    (a : V) (mid : List V) (b : V) : walkWeight s a mid b = s a * s b := by
  induction mid generalizing a with
  | nil => rfl
  | cons c rest ih =>
    rw [walkWeight, ih]
    calc
      s a * s c * (s c * s b) = s a * (s c * s c) * s b := by ring
      _ = s a * s b := by rw [hs c]; ring

/-- Every closed walk with at least one edge has weight one. -/
theorem closedWeight (s : V → ℤ) (hs : ∀ v, s v * s v = 1)
    (a : V) (mid : List V) : walkWeight s a mid a = 1 := by
  rw [endpointWeight s hs, hs a]

/-- If two scalar transformation rules disagree on one symmetry, a
field-valued function satisfying both rules is identically zero. -/
theorem incompatibleWeights {X S K : Type*} [Field K] (transform : S → X → X)
    (u v : S → K) (f : X → K) (hu : ∀ t x, f (transform t x) = u t * f x)
    (hv : ∀ t x, f (transform t x) = v t * f x) (diff : ∃ t, u t ≠ v t) :
    ∀ x, f x = 0 := by
  obtain ⟨t, ht⟩ := diff
  intro x
  have hmul : u t * f x = v t * f x := (hu t x).symm.trans (hv t x)
  have hzero : (u t - v t) * f x = 0 := by rw [sub_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht)

end KeyaiFormal.SignWeights
