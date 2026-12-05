import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! A degree-one polynomial on four ordinary rational marks. This example
concerns a set-membership observation on the affine line. -/
namespace OrbitSeven.LargeSetScopeExample
open Polynomial

def marks : Finset ℚ := {-2,-1,1,2}
def positive : Finset ℚ := {1,2}
def central : Finset ℚ := {-1,1}
def label (q : ℚ) : Bool := decide (0<q)

/-- Number of agreements available to a decoder that observes only membership
of the polynomial value in S. Each of the four marks has equal weight. -/
noncomputable def agreements (f : ℚ[X]) (S : Finset ℚ) (d : Bool → Bool) : ℕ :=
  (marks.filter fun q => d (decide (f.eval q ∈ S))=label q).card

/-- Closed form for the degree-one experiment permits ordinary verified
reduction of the finite counts, without an external evaluator. -/
private theorem agreements_X (S : Finset ℚ) (d : Bool → Bool) :
    agreements X S d = (marks.filter fun q => d (decide (q ∈ S))=label q).card := by
  simp [agreements]

theorem mark_geometry :
    (X : ℚ[X]).natDegree=1 ∧ Function.Injective (fun q : ℚ => (X : ℚ[X]).eval q) ∧
    (∀ q:ℚ, (X:ℚ[X]).eval (-q) = -(X:ℚ[X]).eval q) ∧
    (∀ q:ℚ, q∈marks ↔ -q∈marks) := by
  refine ⟨natDegree_X,by intro x y h; simpa only [eval_X] using h,by simp,?_⟩
  intro q
  simp only [marks,Finset.mem_insert,Finset.mem_singleton]
  grind

/-- The two permitted sets have the same cardinality and membership in each
is itself balanced. For the central set every joint label/observation cell
occurs exactly once. -/
theorem cardinalities_and_independence :
    marks.card=4 ∧ positive.card=2 ∧ central.card=2 ∧ positive⊆marks ∧ central⊆marks ∧
    (∀ a b : Bool, (marks.filter fun q => label q=a ∧ decide (q∈central)=b).card=1) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_⟩
  intro a b
  cases a <;> cases b <;> decide

/-- With the same degree-one, odd, injective observable on the same four
marked rationals, the optimal one-bit decoder can agree on all four inputs
or only two. Only the equally sized membership set is changed. -/
theorem best_agreements :
    agreements X positive id=4 ∧ (∀ d : Bool → Bool, agreements X positive d ≤ 4) ∧
    (∀ d : Bool → Bool, agreements X central d=2) := by
  refine ⟨by rw [agreements_X]; decide,fun d => ?_,fun d => ?_⟩
  · rw [agreements_X]
    exact (Finset.card_filter_le ..).trans (by decide)
  · rw [agreements_X]
    have hf : d = (fun b : Bool => if b then d true else d false) := by
      funext b
      cases b <;> rfl
    rw [hf]
    cases d false <;> cases d true <;> decide

end OrbitSeven.LargeSetScopeExample
