import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- The three affine points of the doubling orbit of an order-seven point, with their
    common line in the given affine coordinates. -/
structure SevenTriple (P : W.Point) where
  s : K
  t : K
  x₀ : K
  x₁ : K
  x₂ : K
  p₀ : W.Nonsingular x₀ (s*x₀+t)
  p₁ : W.Nonsingular x₁ (s*x₁+t)
  p₂ : W.Nonsingular x₂ (s*x₂+t)
  eq₀ : P = .some _ _ p₀
  eq₁ : 2 • P = .some _ _ p₁
  eq₂ : 4 • P = .some _ _ p₂
  d₀₁ : x₀ ≠ x₁
  d₀₂ : x₀ ≠ x₂
  d₁₂ : x₁ ≠ x₂
  n₀ : s*x₀+t ≠ 0
  n₁ : s*x₁+t ≠ 0
  n₂ : s*x₂+t ≠ 0

private theorem affine_multiple (P : W.Point) (hp : addOrderOf P = 7)
    (n : ℕ) (hn : ¬7 ∣ n) :
    ∃ x y, ∃ h : W.Nonsingular x y, n • P = .some x y h := by
  cases hg : n • P with
  | zero =>
    change n • P = 0 at hg
    exact (hn (hp ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hg)).elim
  | some x y h => exact ⟨x,y,h,rfl⟩

private theorem distinct_abscissas (P : W.Point) (hp : addOrderOf P = 7)
    {m n : ℕ} (hne : m % 7 ≠ n % 7) (hop : ¬7 ∣ m+n)
    {x y x' y' : K} {p : W.Nonsingular x y} {q : W.Nonsingular x' y'}
    (hm : m • P = .some _ _ p) (hn : n • P = .some _ _ q) : x ≠ x' := by
  intro hx
  rcases (Point.X_eq_iff (h₁ := p) (h₂ := q)).mp hx with he | he
  · rw [← hm, ← hn, nsmul_inj_mod, hp] at he
    exact hne he
  · rw [← hm, ← hn] at he
    have hsum : (m+n) • P = 0 := by rw [add_nsmul, he, neg_add_cancel]
    exact hop (hp ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsum)

private theorem ordinate_nonzero (h₁ : W.a₁=0) (h₃ : W.a₃=0)
    (P : W.Point) (hp : addOrderOf P = 7)
    {n : ℕ} (hn : ¬7 ∣ n+n) {x y : K} {p : W.Nonsingular x y}
    (he : n • P = .some _ _ p) : y ≠ 0 := by
  intro hy
  have hzero : Point.some _ _ p + Point.some _ _ p = 0 :=
    Point.add_self_of_Y_eq (by simp [negY,h₁,h₃,hy])
  rw [← he, ← add_nsmul] at hzero
  exact hn (hp ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero)

/-- The incidence hypotheses follow from the order of P in the actual point group.
    The statement works in any characteristic where the specified point exists. -/
theorem exists_sevenTriple (h₁ : W.a₁=0) (h₃ : W.a₃=0)
    (P : W.Point) (hp : addOrderOf P = 7) : Nonempty (SevenTriple W P) := by
  obtain ⟨x₀,y₀,p₀,e₀⟩ := affine_multiple W P hp 1 (by decide)
  obtain ⟨x₁,y₁,p₁,e₁⟩ := affine_multiple W P hp 2 (by decide)
  obtain ⟨x₂,y₂,p₂,e₂⟩ := affine_multiple W P hp 4 (by decide)
  have d₀₁ := distinct_abscissas W P hp (m:=1) (n:=2) (by decide) (by decide) e₀ e₁
  have d₀₂ := distinct_abscissas W P hp (m:=1) (n:=4) (by decide) (by decide) e₀ e₂
  have d₁₂ := distinct_abscissas W P hp (m:=2) (n:=4) (by decide) (by decide) e₁ e₂
  have n₀ := ordinate_nonzero W h₁ h₃ P hp (n:=1) (by decide) e₀
  have n₁ := ordinate_nonzero W h₁ h₃ P hp (n:=2) (by decide) e₁
  have n₂ := ordinate_nonzero W h₁ h₃ P hp (n:=4) (by decide) e₂
  have sumZero : (1:ℕ) • P + 2 • P + 4 • P = 0 := by
    rw [← add_nsmul, ← add_nsmul]
    change 7 • P = 0
    rw [← hp, addOrderOf_nsmul_eq_zero]
  have chord := Point.add_of_X_ne' (h₁:=p₀) (h₂:=p₁) d₀₁
  have coord : Point.some x₂ y₂ p₂ =
      Point.some _ _ (nonsingular_negAdd p₀ p₁ (fun h => d₀₁ h.1)) := by
    calc
      _ = -(Point.some _ _ p₀ + Point.some _ _ p₁) := by
        rw [← e₀, ← e₁, ← e₂]
        exact eq_neg_of_add_eq_zero_right sumZero
      _ = _ := by rw [chord, neg_neg]
  obtain ⟨cx,cy⟩ := Point.some.inj coord
  let s := W.slope x₀ x₁ y₀ y₁
  let t := y₀-s*x₀
  have l₀ : y₀ = s*x₀+t := by dsimp [t]; ring
  have l₁ : y₁ = s*x₁+t := by
    have hs : s * (x₀-x₁) = y₀-y₁ :=
      (eq_div_iff (sub_ne_zero.mpr d₀₁)).mp (slope_of_X_ne d₀₁)
    dsimp only [t]
    linear_combination hs
  have l₂ : y₂ = s*x₂+t := by
    change y₂ = s * (W.addX x₀ x₁ s - x₀) + y₀ at cy
    change x₂ = W.addX x₀ x₁ s at cx
    rw [← cx] at cy
    dsimp only [t]
    linear_combination cy
  have e₀' : P = .some _ _ p₀ := by simpa only [one_nsmul] using e₀
  refine ⟨⟨s,t,x₀,x₁,x₂,l₀ ▸ p₀,l₁ ▸ p₁,l₂ ▸ p₂,?_,?_,?_,
    d₀₁,d₀₂,d₁₂,l₀ ▸ n₀,l₁ ▸ n₁,l₂ ▸ n₂⟩⟩
  · simpa only [← l₀] using e₀'
  · simpa only [← l₁] using e₁
  · simpa only [← l₂] using e₂

end OrbitSeven
