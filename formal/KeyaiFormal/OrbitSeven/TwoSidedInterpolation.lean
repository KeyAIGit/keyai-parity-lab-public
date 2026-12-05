import KeyaiFormal.OrbitSeven.PairedInterpolation
import KeyaiFormal.OrbitSeven.WeightedPole

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
variable {K ι : Type*} [Field K] [DecidableEq ι] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Values at each point and its negative are independent inputs. -/
def TwoSidedSeparator (s : Finset ι) {x y : ι → K} (p : ∀ i, W.Equation (x i) (y i))
    (a b : ι → K) (d : ℕ) : Prop :=
  ∃ f : W.CoordinateRing, HasPoleAtMost W h₁ h₂ h₃ f d ∧ ∀ i ∈ s,
    evalPoint W (p i) f = a i ∧ evalPoint W (oppositeEquation W h₁ h₃ (p i)) f = b i

omit [DecidableEq K] [CharZero K] in
private theorem value_coords {x y : K} (p : W.Equation x y) (A B : K[X]) :
    evalPoint W p (A • 1 + B • CoordinateRing.mk W Y) = A.eval x+B.eval x*y := by
  rw [map_add, CoordinateRing.smul, CoordinateRing.smul, mul_one, map_mul]
  rw [evalPoint,AdjoinRoot.evalEval_mk,AdjoinRoot.evalEval_mk,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

omit [DecidableEq K] [CharZero K] in
private theorem less_degree (s : Finset ι) (x c : ι → K) (hx : Set.InjOn x s)
    (A : K[X]) (h : ∀ i ∈ s, A.eval (x i) = c i) :
    (Lagrange.interpolate s x c).degree ≤ A.degree := by
  by_contra! lt
  have eq := Lagrange.eq_interpolate_of_eval_eq _ hx
    (lt_trans lt (Lagrange.degree_interpolate_lt c hx)) h
  exact (lt_irrefl _) (eq ▸ lt)

/-- The two interpolants are the even and odd parts of the data. Their weighted
    degrees give the exact minimum. At fixed points of negation y=0 the labels
    must agree; the odd interpolant sees only the remaining points. -/
theorem two_sided_interpolation_exact (s : Finset ι) (x y a b : ι → K)
    (p : ∀ i, W.Equation (x i) (y i)) (hx : Set.InjOn x s) (d : ℕ) :
    TwoSidedSeparator W h₁ h₂ h₃ s p a b d ↔
      (∀ i ∈ s, y i=0 → a i=b i) ∧
      2 • (Lagrange.interpolate s x (fun i => (a i+b i)/2)).degree ≤ (d:WithBot ℕ) ∧
      2 • (Lagrange.interpolate (s.filter (fun i => y i≠0)) x
        (fun i => (a i-b i)/(2*y i))).degree + 3 ≤ (d:WithBot ℕ) := by
  let S := s.filter (fun i => y i≠0)
  let g (i : ι) := (a i+b i)/2
  let h (i : ι) := (a i-b i)/(2*y i)
  let A := Lagrange.interpolate s x g
  let B := Lagrange.interpolate S x h
  have hXS : Set.InjOn x S := hx.mono (fun i hi => (Finset.mem_filter.mp hi).1)
  change _ ↔ _ ∧ 2 • A.degree ≤ _ ∧ 2 • B.degree + 3 ≤ _
  constructor
  · rintro ⟨f,hf,v⟩
    obtain ⟨U,V,rfl⟩ := CoordinateRing.exists_smul_basis_eq f
    have eq (i : ι) (hi : i∈s) := v i hi
    simp only [value_coords,mul_neg] at eq
    have ha (i : ι) (hi : i∈s) : U.eval (x i)=g i := by
      dsimp [g]
      linear_combination ((eq i hi).1+(eq i hi).2)/2
    have hb (i : ι) (hi : i∈S) : V.eval (x i)=h i := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
      apply (eq_div_iff (mul_ne_zero (by norm_num) h2)).mpr
      linear_combination (eq i h1).1-(eq i h1).2
    have hd := (pole_iff_norm_degree W h₁ h₂ h₃ _ d).mp hf
    rw [CoordinateRing.degree_norm_smul_basis,max_le_iff] at hd
    have ad := less_degree s x g hx U ha
    have bd := less_degree S x h hXS V hb
    refine ⟨?_,(nsmul_le_nsmul_right ad 2).trans hd.1,
      (add_le_add_left (nsmul_le_nsmul_right bd 2) 3).trans ?_⟩
    · intro i hi hy
      obtain ⟨h1,h2⟩ := eq i hi
      simp [hy] at h1 h2
      exact h1.symm.trans h2
    · simpa only [add_comm 3] using hd.2
  · rintro ⟨ok,hA,hB⟩
    refine ⟨A • 1 + B • CoordinateRing.mk W Y,?_,?_⟩
    · apply (pole_iff_norm_degree W h₁ h₂ h₃ _ d).mpr
      rw [CoordinateRing.degree_norm_smul_basis,max_le_iff]
      exact ⟨hA,hB⟩
    · intro i hi
      have va : A.eval (x i)=g i := Lagrange.eval_interpolate_at_node _ hx hi
      rw [value_coords,value_coords,va]
      by_cases hy : y i=0
      · have eq := ok i hi hy
        simp [g,hy,eq]
      · have vb : B.eval (x i)=h i := Lagrange.eval_interpolate_at_node _ hXS (Finset.mem_filter.mpr ⟨hi,hy⟩)
        rw [vb]
        dsimp [g,h]
        constructor <;> field_simp <;> ring

end OrbitSeven
