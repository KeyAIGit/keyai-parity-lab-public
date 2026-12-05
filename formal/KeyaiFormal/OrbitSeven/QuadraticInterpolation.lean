import Mathlib.LinearAlgebra.Lagrange

open Polynomial

namespace OrbitSeven

/-- Arbitrary values on three distinct field elements are attained by a polynomial
    of degree at most two, including the zero polynomial for zero data. -/
theorem exists_quadratic_interpolant {K : Type*} [Field K] {x₀ x₁ x₂ : K}
    (h₀₁ : x₀ ≠ x₁) (h₀₂ : x₀ ≠ x₂) (h₁₂ : x₁ ≠ x₂) (v₀ v₁ v₂ : K) :
    ∃ q : K[X], q.natDegree ≤ 2 ∧ q.eval x₀ = v₀ ∧ q.eval x₁ = v₁ ∧ q.eval x₂ = v₂ := by
  classical
  let nodes : Finset K := {x₀, x₁, x₂}
  let values (x : K) := if x = x₀ then v₀ else if x = x₁ then v₁ else v₂
  have inj : Set.InjOn id (nodes : Set K) := Function.injective_id.injOn
  have card : nodes.card = 3 := by simp [nodes, h₀₁, h₀₂, h₁₂]
  refine ⟨Lagrange.interpolate nodes id values, ?_, ?_, ?_, ?_⟩
  · exact natDegree_le_of_degree_le (by simpa [card] using Lagrange.degree_interpolate_le values inj)
  · simpa [values] using Lagrange.eval_interpolate_at_node values inj (show x₀ ∈ nodes by simp [nodes])
  · simpa [values, h₀₁.symm] using
      Lagrange.eval_interpolate_at_node values inj (show x₁ ∈ nodes by simp [nodes])
  · simpa [values, h₀₂.symm, h₁₂.symm] using
      Lagrange.eval_interpolate_at_node values inj (show x₂ ∈ nodes by simp [nodes])

end OrbitSeven
