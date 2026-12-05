import Mathlib

namespace KeyaiFormal.SignWeights

universe v x s k

/-- Product of endpoint weights on edges listed by start, intermediate
vertices and end. An empty list of intermediate vertices gives one edge. -/
def walkWeight {V : Type v} (weight : V → ℤ) (a : V) : List V → V → ℤ
  | [], b => weight a * weight b
  | c :: rest, b => (weight a * weight c) * walkWeight weight c rest b

/-- Intermediate vertex signs cancel in pairs along a walk. -/
def EndpointWeightStatement : Prop :=
  ∀ {V : Type v} (weight : V → ℤ), (∀ v, weight v * weight v = 1) →
    ∀ (a : V) (mid : List V) (b : V), walkWeight weight a mid b = weight a * weight b

/-- A closed walk of positive length has unit weight. -/
def ClosedWeightStatement : Prop :=
  ∀ {V : Type v} (weight : V → ℤ), (∀ v, weight v * weight v = 1) →
    ∀ (a : V) (mid : List V), walkWeight weight a mid a = 1

/-- Incompatible scalar transformation rules force pointwise vanishing. -/
def IncompatibleWeightsStatement : Prop :=
  ∀ {X : Type x} {S : Type s} {K : Type k} [Field K] (transform : S → X → X)
    (u v : S → K) (f : X → K), (∀ t x, f (transform t x) = u t * f x) →
    (∀ t x, f (transform t x) = v t * f x) → (∃ t, u t ≠ v t) → ∀ x, f x = 0

end KeyaiFormal.SignWeights
