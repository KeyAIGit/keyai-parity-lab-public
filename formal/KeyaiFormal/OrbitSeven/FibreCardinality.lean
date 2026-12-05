import KeyaiFormal.OrbitSeven.FreeFibreLower
import KeyaiFormal.OrbitSeven.FibreRank
import KeyaiFormal.OrbitSeven.OrbitDivisors

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

private theorem linear_coordinate {m : ℕ} [Infinite K] (x y : Fin m → K)
    (hxy : Function.Injective (fun i => (x i,y i))) :
    ∃ c : K, Function.Injective (fun i => x i + c*y i) := by
  classical
  let bad := Finset.univ.image (fun ij : Fin m × Fin m => (x ij.2-x ij.1)/(y ij.1-y ij.2))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c,fun i j eq => ?_⟩
  change x i + c*y i = x j + c*y j at eq
  by_cases h : y i=y j
  · exact hxy (Prod.ext (add_right_cancel (h ▸ eq)) h)
  · exfalso
    apply hc
    apply Finset.mem_image.mpr
    exact ⟨(i,j),Finset.mem_univ _,((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linear_combination eq)).symm⟩

private theorem section_value {m : ℕ} [Infinite K] (pt : Fin m → W.Point)
    (inj : Function.Injective pt) (nz : ∀ i, pt i ≠ 0) :
    ∃ X : W.FunctionField, ∃ v : Fin m → K, Function.Injective v ∧
      ∀ i, HasFiniteValue W X (v i) (pt i) := by
  classical
  have coords (i) : ∃ x y : K, ∃ h : W.Nonsingular x y, pt i = .some x y h := by
    cases e : pt i with
    | zero => exact (nz i e).elim
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose x y p hp using coords
  obtain ⟨c,hc⟩ := linear_coordinate x y (fun i j eq => inj (by
    rw [hp i,hp j,Point.some.injEq]
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩))
  let f := CoordinateRing.mk W (C X + C (C c)*Y)
  refine ⟨algebraMap _ _ f,fun i => x i + c*y i,hc,fun i => ?_⟩
  rw [hp i]
  refine ⟨f,1,by rw [map_one]; exact one_ne_zero,by rw [map_one,mul_one],?_⟩
  rw [map_one,mul_one]
  change evalPoint W (p i).1 (CoordinateRing.mk W (C X+C (C c)*Y)) = x i+c*y i
  rw [evalPoint,AdjoinRoot.evalEval_mk]
  simp [Polynomial.evalEval]

/-- The cardinality of any finite collection of distinct affine rational points
    in a fibre bounds the field degree of the rational function from below. -/
theorem fibre_card_le_rank [Infinite K] {m : ℕ} (pt : Fin m → W.Point)
    (inj : Function.Injective pt) (nz : ∀ i, pt i ≠ 0) (F : W.FunctionField) (r : K)
    (vals : ∀ i, HasFiniteValue W F r (pt i)) (nc : F ≠ algebraMap K _ r) :
    (m : Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField := by
  obtain ⟨X,v,hv,hX⟩ := section_value W pt inj nz
  have h := finite_independent_over_simple F (fun i : Fin m => X^(i:ℕ))
    (FreeFibreLower.no_relation W F X r pt v vals hX hv nc)
  simpa using h.cardinal_lift_le_rank

end OrbitSeven
