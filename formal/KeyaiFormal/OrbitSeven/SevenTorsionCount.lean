import KeyaiFormal.OrbitSeven.TorsionTriple
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Set.Card

/-! A geometric finite bound for the seven-torsion subgroup on y²=x³+b.
    The proof uses three doublings and counts roots of an auxiliary polynomial. -/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
namespace ThreeDoublings

variable {K : Type*} [Field K]

private def num {R : Type*} [CommRing R] (b u v : R) := u*(u^3-8*b*v^3)
private def den {R : Type*} [CommRing R] (b u v : R) := 4*v*(u^3+b*v^3)

private noncomputable def iter (b : K) : ℕ → K[X] × K[X]
  | 0 => (X,1)
  | k+1 =>
    let p := iter b k
    (num (C b) p.1 p.2, den (C b) p.1 p.2)

private noncomputable def fixedPoly (b : K) : K[X] :=
  (iter b 3).1 - X * (iter b 3).2

private theorem iter_degree (b : K) (k : ℕ) :
    (iter b k).1.natDegree ≤ 4^k ∧ (iter b k).2.natDegree ≤ 4^k := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    let u := (iter b k).1
    let v := (iter b k).2
    have hu : u.natDegree ≤ 4^k := ih.1
    have hv : v.natDegree ≤ 4^k := ih.2
    have hu3 : (u^3).natDegree ≤ 3*4^k := (natDegree_pow_le ..).trans (by omega)
    have hv3 : (v^3).natDegree ≤ 3*4^k := (natDegree_pow_le ..).trans (by omega)
    have h8 : (8 * C b * v^3).natDegree ≤ 3*4^k := by
      change ((C 8)*C b*v^3).natDegree ≤ _
      rw [← map_mul]
      exact (natDegree_C_mul_le ..).trans hv3
    have h4 : (4*v).natDegree ≤ 4^k := (natDegree_C_mul_le 4 v).trans hv
    have hsum : (u^3 + C b * v^3).natDegree ≤ 3*4^k :=
      natDegree_add_le_of_degree_le hu3 ((natDegree_C_mul_le ..).trans hv3)
    have hsub : (u^3 - 8*C b * v^3).natDegree ≤ 3*4^k :=
      (natDegree_sub_le ..).trans (max_le hu3 h8)
    constructor
    · change (u*(u^3-8*C b*v^3)).natDegree ≤ _
      exact (natDegree_mul_le ..).trans ((Nat.add_le_add hu hsub).trans (by rw [pow_succ 4 k]; omega))
    · change (4*v*(u^3+C b*v^3)).natDegree ≤ _
      exact (natDegree_mul_le ..).trans ((Nat.add_le_add h4 hsum).trans (by rw [pow_succ 4 k]; omega))

private theorem fixedPoly_degree (b : K) : (fixedPoly b).natDegree ≤ 65 := by
  obtain ⟨h₁,h₂⟩ := iter_degree b 3
  apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · exact h₁.trans (by decide)
  · exact (natDegree_mul_le ..).trans (by rw [natDegree_X]; omega)

private theorem fixedPoly_ne_zero [CharZero K] [IsAlgClosed K] (b : K) (hb : b ≠ 0) : fixedPoly b ≠ 0 := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-b) (show 0 < 3 by decide)
  have h₀ : u ≠ 0 := by rintro rfl; simp [hb] at hu
  have h₁ : (iter b 1).1.eval u = -9*b*u := by simp [iter,num,hu]; ring
  have h₂ : (iter b 1).2.eval u = 0 := by simp [iter,den,hu]
  have step (k : ℕ) (hn : (iter b k).1.eval u ≠ 0) (hd : (iter b k).2.eval u = 0) :
      (iter b (k+1)).1.eval u ≠ 0 ∧ (iter b (k+1)).2.eval u = 0 := by
    simp [iter,num,den,hn,hd]
  have e₂ := step 1 (by rw [h₁]; exact mul_ne_zero (mul_ne_zero (by norm_num) hb) h₀) h₂
  have e₃ := step 2 e₂.1 e₂.2
  intro h
  have he := congrArg (Polynomial.eval u) h
  simp [fixedPoly,e₃.2,e₃.1] at he

private theorem step_eval {b x₀ x x' : K} (k : ℕ)
    (h : (iter b k).1.eval x₀ = x*(iter b k).2.eval x₀)
    (hnext : 4*(x^3+b)*x' = x*(x^3-8*b)) :
    (iter b (k+1)).1.eval x₀ = x'*(iter b (k+1)).2.eval x₀ := by
  simp only [iter,num,den,eval_mul,eval_sub,eval_add,eval_pow,eval_C,eval_ofNat,h]
  linear_combination -((iter b k).2.eval x₀)^4*hnext

variable [CharZero K] [DecidableEq K] (W : Affine K)
variable (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0) (h₄ : W.a₄ = 0)

include h₁ h₂ h₃ h₄ in
private theorem double_coords {x y x' y' : K} (p : W.Nonsingular x y)
    (q : W.Nonsingular x' y') (hy : y ≠ 0)
    (hd : (2:ℕ) • (.some x y p : W.Point) = .some x' y' q) :
    4*(x^3+W.a₆)*x' = x*(x^3-8*W.a₆) := by
  have hE : y^2=x^3+W.a₆ := by simpa [equation_iff,h₁,h₂,h₃,h₄] using p.1
  have hneg : y ≠ W.negY x y := by
    rw [negY,h₁,h₃]; simp only [zero_mul,sub_zero]; intro hh
    exact hy (by linear_combination hh / 2)
  have hs : W.slope x x y y = 3*x^2/(2*y) := by
    rw [slope_of_Y_ne rfl hneg]; simp [negY,h₁,h₂,h₃,h₄,two_mul]
  rw [two_nsmul,Point.add_self_of_Y_ne hneg,Point.some.injEq] at hd
  have h := hd.1
  simp only [hs,addX,h₁,h₂,zero_mul,add_zero,sub_zero] at h
  field_simp [hy] at h
  calc
    4*(x^3+W.a₆)*x' = 4*y^2*x' := by rw [hE]
    _ = 9*x^4-8*x*y^2 := by linear_combination -h
    _ = x*(x^3-8*W.a₆) := by linear_combination -8*x*hE

include h₁ h₂ h₃ h₄ in
private theorem fixed_root {x y : K} (p : W.Nonsingular x y)
    (h7 : (7:ℕ) • (.some x y p : W.Point) = 0) :
    IsRoot (fixedPoly W.a₆) x := by
  let P : W.Point := .some x y p
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : addOrderOf P = 7 := addOrderOf_eq_prime h7 (Point.some_ne_zero p)
  obtain ⟨T⟩ := exists_sevenTriple W h₁ h₃ P hp
  have d1 : (2:ℕ) • (.some _ _ T.p₀ : W.Point) = .some _ _ T.p₁ := by
    rw [← T.eq₀,T.eq₁]
  have d2 : (2:ℕ) • (.some _ _ T.p₁ : W.Point) = .some _ _ T.p₂ := by
    rw [← T.eq₁,← mul_smul]; exact T.eq₂
  have d4 : (2:ℕ) • (.some _ _ T.p₂ : W.Point) = .some _ _ T.p₀ := by
    rw [← T.eq₂, ← mul_smul,← T.eq₀]
    change (7+1:ℕ) • P = P
    rw [add_nsmul,one_nsmul, show (7:ℕ) • P = 0 from h7,zero_add]
  have v0 : (iter W.a₆ 0).1.eval T.x₀ = T.x₀*(iter W.a₆ 0).2.eval T.x₀ := by simp [iter]
  have v1 := step_eval 0 v0 (double_coords W h₁ h₂ h₃ h₄ T.p₀ T.p₁ T.n₀ d1)
  have v2 := step_eval 1 v1 (double_coords W h₁ h₂ h₃ h₄ T.p₁ T.p₂ T.n₁ d2)
  have v3 := step_eval 2 v2 (double_coords W h₁ h₂ h₃ h₄ T.p₂ T.p₀ T.n₂ d4)
  have hxr : x = T.x₀ := (Point.some.inj T.eq₀).1
  rw [hxr]
  change (fixedPoly W.a₆).eval T.x₀=0
  simp only [fixedPoly,eval_sub,eval_mul,eval_X]
  exact sub_eq_zero.mpr v3

include h₁ h₂ h₃ h₄ in
/-- On the short curve y²=x³+b, the seven-torsion points form a finite set.
    At most 65 admissible abscissas and two ordinates per abscissa suffice. -/
theorem seven_torsion_bound [IsAlgClosed K] (hb : W.a₆ ≠ 0) :
    {P : W.Point | (7:ℕ) • P = 0}.Finite ∧
    {P : W.Point | (7:ℕ) • P = 0}.ncard ≤ 131 := by
  classical
  let xs := (fixedPoly W.a₆).roots.toFinset
  let ys (x : K) := ((X:K[X])^2-C (x^3+W.a₆)).roots.toFinset
  let fibre (x : K) := (ys x).image (fun y => (x,y))
  let pairs := xs.biUnion fibre
  let pt (xy : K×K) : W.Point :=
    if h : W.Nonsingular xy.1 xy.2 then Point.some xy.1 xy.2 h else 0
  let pts := insert (0:W.Point) (pairs.image pt)
  have hxs : xs.card ≤ 65 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fixedPoly_degree W.a₆))
  have hys (x : K) : (ys x).card ≤ 2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq natDegree_X_pow_sub_C)
  have hpc : pairs.card ≤ 130 := calc
    pairs.card ≤ ∑ x ∈ xs, (fibre x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ xs, 2 := Finset.sum_le_sum (fun x _ => Finset.card_image_le.trans (hys x))
    _ ≤ 130 := by simpa using (Nat.mul_le_mul_right 2 hxs)
  have hpc' : pts.card ≤ 131 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_image_le.trans hpc) 1)
  have hsub : {P : W.Point | (7:ℕ) • P = 0} ⊆ (pts : Set W.Point) := by
    intro P h7
    cases P with
    | zero => exact Finset.mem_insert_self ..
    | some x y h =>
      have hx : x ∈ xs :=
        Multiset.mem_toFinset.mpr ((mem_roots (fixedPoly_ne_zero W.a₆ hb)).mpr
          (fixed_root W h₁ h₂ h₃ h₄ h h7))
      have hE : y^2=x^3+W.a₆ := by simpa [equation_iff,h₁,h₂,h₃,h₄] using h.1
      have hy : y ∈ ys x := by
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 2) _)).mpr
        simp [IsRoot.def,hE]
      have hm : (x,y) ∈ pairs :=
        Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,hy,rfl⟩⟩
      have hm' := Finset.mem_image_of_mem pt hm
      apply Finset.mem_insert_of_mem
      simpa [pt,h] using hm'
  exact ⟨pts.finite_toSet.subset hsub,
    (Set.ncard_le_ncard hsub pts.finite_toSet).trans ((Set.ncard_coe_finset _).le.trans hpc')⟩

end ThreeDoublings
end OrbitSeven
