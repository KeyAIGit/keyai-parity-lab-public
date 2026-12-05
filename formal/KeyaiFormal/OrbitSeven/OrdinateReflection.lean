import KeyaiFormal.OrbitSeven.OrbitLabels
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.OrdinateReflection
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

omit [DecidableEq K] in
/-- Reflection carries the affine ordinate to its negative and fixes the
point at infinity, whose ordinate is absent. -/
theorem ordinate_neg (h₁ : W.a₁=0) (h₃ : W.a₃=0) (P : W.Point) :
    ordinate W (-P) = (ordinate W P).map Neg.neg := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some]
    change some (W.negY x y)=some (-y)
    simp [negY,h₁,h₃]

/-- A fixed finite ordinate cuts out at most three distinct rational
points, even in positive characteristic or at a multiple root. -/
theorem ordinate_fibre_card_le_three (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (T : Finset W.Point) (r : K) :
    (T.filter (fun P => ordinate W P=some r)).card ≤ 3 := by
  classical
  let q : K[X] := C W.a₄ * X + C (W.a₆-r^2)
  let f : K[X] := X^3+q
  have dq : q.natDegree ≤ 1 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le ..).trans (le_of_eq natDegree_X)) (by rw [natDegree_C]; decide)
  have deg : f.natDegree=3 := by
    dsimp only [f]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),natDegree_X_pow]
  have fn : f≠0 := by intro z; rw [z,natDegree_zero] at deg; contradiction
  let pt (x:K) : W.Point := if h : W.Nonsingular x r then .some x r h else 0
  have sub : T.filter (fun P => ordinate W P=some r) ⊆ f.roots.toFinset.image pt := by
    intro P hp
    have e := (Finset.mem_filter.mp hp).2
    cases P with
    | zero => contradiction
    | some x y h =>
      change some y=some r at e
      obtain rfl : y=r := Option.some.inj e
      have eq := h.1
      rw [Affine.equation_iff'] at eq
      simp only [h₁,h₂,h₃,zero_mul,add_zero] at eq
      apply Finset.mem_image.mpr
      refine ⟨x,Multiset.mem_toFinset.mpr ((mem_roots fn).mpr ?_),by simp [pt,h]⟩
      change f.eval x=0
      simp only [f,q,eval_add,eval_mul,eval_X,eval_C,eval_pow]
      linear_combination -eq
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq deg)))

/-- The one-sided boundary under negation; its cardinal is the number of
coordinate values accepted on precisely the indicated side. -/
def boundary (S : Finset K) : Finset K := S.filter (fun y => -y ∉ S)

/-- Each pair with different answers contributes its accepted orientation
once whenever the point set is closed under negation. This bound also holds
for an arbitrary finite set without that closure assumption. -/
theorem one_sided_point_bound (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (T : Finset W.Point) (S : Finset K) :
    (T.filter (fun P => ordinate W P ∈ S.image some ∧ ordinate W (-P) ∉ S.image some)).card ≤ 3*(boundary S).card := by
  classical
  let D := T.filter (fun P => ordinate W P ∈ S.image some ∧ ordinate W (-P) ∉ S.image some)
  let y (P : W.Point) : K := (ordinate W P).getD 0
  have hit {P} (hp : P∈D) : ordinate W P=some (y P) ∧ y P∈boundary S := by
    obtain ⟨_,h,h'⟩ := Finset.mem_filter.mp hp
    obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp h
    have ey : y P=v := by simp [y,←ev]
    rw [ey]
    refine ⟨ev.symm,Finset.mem_filter.mpr ⟨hv,?_⟩⟩
    intro ne
    apply h'
    rw [ordinate_neg W h₁ h₃,←ev]
    exact Finset.mem_image_of_mem _ ne
  apply Finset.card_le_mul_card_image_of_maps_to (f:=y) (fun P hp => (hit hp).2) 3
  intro r _
  apply (Finset.card_le_card (t:=T.filter (fun P => ordinate W P=some r)) ?_).trans (ordinate_fibre_card_le_three W h₁ h₂ h₃ T r)
  intro P hp
  obtain ⟨d,ey⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d).1,ey ▸ (hit d).1⟩

/-- Adding one endpoint to any negation-stable set can create at most three
asymmetric point pairs, independently of the size of the original set. -/
theorem one_extra_ordinate (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (T : Finset W.Point) (S : Finset K) (symm : ∀ y∈S,-y∈S) (a : K) :
    (T.filter (fun P => ordinate W P ∈ (insert a S).image some ∧
      ordinate W (-P) ∉ (insert a S).image some)).card ≤ 3 := by
  have sub : boundary (insert a S) ⊆ {a} := by
    intro y h
    obtain ⟨mem,nmem⟩ := Finset.mem_filter.mp h
    rcases Finset.mem_insert.mp mem with rfl|yes
    · exact Finset.mem_singleton_self _
    · exact (nmem (Finset.mem_insert_of_mem (symm y yes))).elim
  have le := Finset.card_le_card sub
  rw [Finset.card_singleton] at le
  exact (one_sided_point_bound W h₁ h₂ h₃ T (insert a S)).trans (by omega)

namespace Seven

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The constant 3 is attained on a smooth seven-element-field example. -/
abbrev curve : Affine (ZMod 7) := ⟨0,0,0,0,3⟩

theorem smooth : curve.IsElliptic := ⟨by
  apply isUnit_iff_ne_zero.mpr
  decide⟩

private theorem onCurve (x : ZMod 7) (hx : x^3=1) : curve.Nonsingular x 2 := by
  letI := smooth
  apply curve.equation_iff_nonsingular.mp
  rw [equation_iff']
  simp only [zero_mul,add_zero,hx]
  decide

private def a : curve.Point := .some 1 2 (onCurve 1 (by decide))
private def b : curve.Point := .some 2 2 (onCurve 2 (by decide))
private def c : curve.Point := .some 4 2 (onCurve 4 (by decide))

/-- Three reflected pairs at the additional endpoint 2. The centered
field interval {-1,0,1} grows to {-1,0,1,2}. -/
theorem three_endpoint_pairs :
    ∃ T : Finset curve.Point, (∀ P∈T,-P∈T) ∧
      (T.filter (fun P => ordinate curve P ∈ (({-1,0,1,2} : Finset (ZMod 7)).image some) ∧
        ordinate curve (-P) ∉ (({-1,0,1,2} : Finset (ZMod 7)).image some))).card = 3 := by
  let T : Finset curve.Point := {a,b,c,-a,-b,-c}
  refine ⟨T,?_,?_⟩
  · intro P hp
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · change (({a,b,c,-a,-b,-c} : Finset curve.Point).filter _).card = 3
    decide

end Seven

end OrbitSeven.OrdinateReflection
