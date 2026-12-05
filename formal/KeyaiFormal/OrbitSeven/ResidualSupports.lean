import KeyaiFormal.OrbitSeven.PointJetLength
import KeyaiFormal.OrbitSeven.MultiplicityExtension

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PointJets
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- Colength of every power of a reduced divisor augmented by a single
residual point. Repetition increases that point's multiplicity, while
the point at infinity contributes zero affine length. -/
theorem augmented_ideal_power_length {m : ℕ} (a : Fin m → W.Point)
    (ai : Function.Injective a) (az : ∀ i,a i≠0) (u : W.Point) (k : ℕ) :
    Module.Finite K (W.CoordinateRing ⧸ (pointIntegralIdeal W u * ∏ i,pointIntegralIdeal W (a i))^k) ∧
    Module.finrank K (W.CoordinateRing ⧸ (pointIntegralIdeal W u * ∏ i,pointIntegralIdeal W (a i))^k)
      = (m + (if u=0 then 0 else 1)) * k := by
  classical
  have powprod : (∏ i,pointIntegralIdeal W (a i))^k = ∏ i,(pointIntegralIdeal W (a i))^k :=
    (Finset.prod_pow _ _ _).symm
  by_cases uz : u=0
  · subst u
    have e : pointIntegralIdeal W 0 = 1 := rfl
    rw [e,one_mul,if_pos rfl,add_zero,powprod]
    simpa using weighted_point_length W a ai az (fun _ => k)
  by_cases hr : u ∈ Set.range a
  · obtain ⟨j,rfl⟩ := hr
    let w (i : Fin m) := (if i=j then k else 0) + k
    have prod : (pointIntegralIdeal W (a j) * ∏ i,pointIntegralIdeal W (a i))^k =
        ∏ i,(pointIntegralIdeal W (a i))^w i := by
      dsimp only [w]
      simp only [pow_add,Finset.prod_mul_distrib,mul_pow,Finset.prod_pow]
      congr 1
      symm
      rw [Finset.prod_eq_single j (fun i _ hi => by rw [if_neg hi,pow_zero])
        (fun h => (h (Finset.mem_univ _)).elim),if_pos rfl]
    have wt : (∑ i,w i) = k + m*k := by simp [w,Finset.sum_add_distrib]
    rw [prod,if_neg uz]
    simpa only [wt,Nat.add_mul,one_mul,Nat.add_comm] using weighted_point_length W a ai az w
  have ex := weighted_point_length W (Fin.cons (α:=fun _ => W.Point) u a)
    (Fin.cons_injective_iff.mpr ⟨hr,ai⟩) (Fin.cases uz az) (fun _ => k)
  have ep : (∏ i,(pointIntegralIdeal W (Fin.cons (α:=fun _ => W.Point) u a i))^k) =
      (pointIntegralIdeal W u)^k * ∏ i,(pointIntegralIdeal W (a i))^k := Fin.prod_univ_succ _
  rw [ep] at ex
  rw [if_neg uz,mul_pow,powprod]
  simpa using ex

end OrbitSeven.PointJets

namespace OrbitSeven
variable {G : Type*} [AddCommGroup G]

/-- A residual point u can be used exactly when it avoids the opposite
support, its translate avoids the first support, and neither is O.
This characterization allows repeated points on their own sides. -/
theorem affine_residual_pair_iff {m : ℕ} (a b : Fin m → G)
    (dis : Disjoint (Set.range a) (Set.range b)) (dif : ∑ i,a i ≠ ∑ i,b i) :
    (∃ u v : G, u≠0 ∧ v≠0 ∧
      Disjoint (Set.range (Fin.cons (α:=fun _ => G) u a)) (Set.range (Fin.cons (α:=fun _ => G) v b)) ∧
      ∑ i, Fin.cons (α:=fun _ => G) u a i = ∑ i, Fin.cons (α:=fun _ => G) v b i) ↔
    ∃ u : G, u≠0 ∧ u+((∑ i,a i) - ∑ i,b i)≠0 ∧ u ∉ Set.range b ∧
      u+((∑ i,a i) - ∑ i,b i) ∉ Set.range a := by
  let δ := (∑ i,a i) - ∑ i,b i
  have d0 : δ≠0 := sub_ne_zero.mpr dif
  constructor
  · rintro ⟨u,v,uz,vz,d,s⟩
    have he : v=u+δ := by
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at s
      dsimp [δ]
      calc
        v = (v+∑ i,b i) - ∑ i,b i := (add_sub_cancel_right ..).symm
        _ = _ := by rw [←s]; abel
    refine ⟨u,uz,he ▸ vz,?_,?_⟩
    · rintro ⟨j,h⟩
      exact Set.disjoint_left.mp d (Set.mem_range_self 0) ⟨j.succ,h⟩
    · rintro ⟨j,h⟩
      exact Set.disjoint_left.mp d ⟨j.succ, h.trans he.symm⟩ (Set.mem_range_self 0)
  · rintro ⟨u,uz,vz,ub,va⟩
    have uv : u≠u+δ := fun h => d0 (add_left_cancel (b:=δ) (c:=0) (h.symm.trans (add_zero u).symm))
    refine ⟨u,u+δ,uz,vz,?_,?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨i,rfl⟩ ⟨j,h⟩
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact uv h.symm
      · exact ub ⟨_,h⟩
      · exact va ⟨_,h.symm⟩
      · exact Set.disjoint_left.mp dis ⟨_,rfl⟩ ⟨_,h⟩
    · simp [Fin.sum_univ_succ,δ]
      abel

/-- The cyclic group of order three has disjoint affine singleton supports
for which every balanced residual pair uses O. -/
theorem cyclic_three_needs_infinity :
    ¬ ∃ u v : ZMod 3, u≠0 ∧ v≠0 ∧ u≠2 ∧ v≠1 ∧ u+1=v+2 := by decide

end OrbitSeven
