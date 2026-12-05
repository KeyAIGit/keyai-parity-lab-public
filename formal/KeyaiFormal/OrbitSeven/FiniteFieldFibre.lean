import KeyaiFormal.OrbitSeven.FibreCardinality
import KeyaiFormal.OrbitSeven.AffineCosetSections

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

private theorem sum_at_point {x y : K} {p : W.Nonsingular x y} {ι : Type*}
    (s : Finset ι) (f : ι → W.FunctionField) (v : ι → K) (h : ∀ i∈s, At W p (f i) (v i)) :
    At W p (∑ i∈s,f i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty,map_zero] using at_const W p (0:K)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact at_add W (h _ (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The residue data needed for the fibre lower bound over an arbitrary field.
CRT gives one coordinate-ring element for each Kronecker delta on the fibre.
The points need not have distinct individual coordinates or scalar encodings. -/
theorem fibre_residue_basis {n : ℕ} (pt : Fin n → W.Point) (inj : Function.Injective pt)
    (nz : ∀ j,pt j≠0) :
    ∃ X : Fin n → W.CoordinateRing, ∀ i j,
      HasFiniteValue W (algebraMap _ W.FunctionField (X i)) (if i=j then 1 else 0) (pt j) := by
  classical
  let I (j : Fin n) := pointIntegralIdeal W (pt j)
  have pair : Pairwise (Function.onFun IsCoprime I) := by
    intro i j ine
    haveI := point_maximal W _ (nz i)
    haveI := point_maximal W _ (nz j)
    exact Ideal.isCoprime_of_isMaximal fun h => ine (inj (integrals_inj W h))
  choose X hX using fun i : Fin n => Ideal.pi_quotient_surjective pair
    (fun j => Ideal.Quotient.mk (I j) (if i=j then 1 else 0))
  refine ⟨X,fun i j => ?_⟩
  have hk := Ideal.Quotient.eq.mp (hX i j)
  change X i - (if i=j then 1 else 0) ∈ pointIntegralIdeal W (pt j) at hk
  cases e : pt j with
  | zero => exact (nz j e).elim
  | some x y pp =>
    rw [e,←eval_kernel_eq_pointIdeal W pp,RingHom.mem_ker,map_sub,sub_eq_zero] at hk
    refine ⟨X i,1,by rw [map_one]; exact one_ne_zero,by rw [map_one,mul_one],?_⟩
    rw [map_one,mul_one,hk]
    by_cases h : i=j
    · simp only [if_pos h,map_one]
    · simp only [if_neg h,map_zero]

private theorem independent_residue_lifts {n : ℕ} (F : W.FunctionField) (r : K)
    (pt : Fin n → W.Point) (vals : ∀ j, HasFiniteValue W F r (pt j))
    (nc : F≠algebraMap K W.FunctionField r) (u : Fin n → W.FunctionField)
    (hU : ∀ i j, HasFiniteValue W (u i) (if i=j then 1 else 0) (pt j)) :
    LinearIndependent (IntermediateField.adjoin K {F}) u := by
  classical
  apply finite_independent_over_simple
  intro p eq
  suffices all : ∀ N : ℕ, ∀ t : Fin n → K[X], (∑ i,(t i).natDegree)=N →
      (∑ i,aeval F (t i)*u i)=0 → ∀ j,t j=0 by exact all _ p rfl eq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro t sum rel
    have ev (j : Fin n) : (t j).eval r=0 := by
      have hv := vals j
      cases e : pt j with
      | zero => rw [e] at hv; exact hv.elim
      | some x y pp =>
        rw [e] at hv
        have hres (i : Fin n) : At W pp (u i) (if i=j then 1 else 0) := by
          have ku := hU i j
          rw [e] at ku
          exact ku
        have h := sum_at_point W Finset.univ (fun i => aeval F (t i)*u i)
          (fun i => (t i).eval r * (if i=j then 1 else 0))
          (fun i _ => at_mul W (at_poly W hv _) (hres i))
        rw [rel] at h
        have z := finite_value_unique W h (by simpa only [map_zero] using at_const W pp (0:K))
        simpa [mul_ite] using z
    choose q he using fun i => dvd_iff_isRoot.mpr (ev i)
    by_cases hq : ∀ i,q i=0
    · intro i; rw [he i,hq i,mul_zero]
    obtain ⟨j,hj⟩ := not_forall.mp hq
    have deg (i) (hn : q i≠0) : (t i).natDegree=1+(q i).natDegree := by
      rw [he i,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C]
    have lt : (∑ i,(q i).natDegree)<N := by
      rw [←sum]
      apply Finset.sum_lt_sum
      · intro i _
        by_cases h : q i=0
        · simp [h]
        · rw [deg i h]; omega
      · exact ⟨j,Finset.mem_univ j,by rw [deg j hj]; omega⟩
    have fact : (F-algebraMap K _ r)*(∑ i,aeval F (q i)*u i)=0 := by
      rw [Finset.mul_sum,←rel]
      apply Finset.sum_congr rfl
      intro i _
      rw [he i,map_mul,map_sub,aeval_X,aeval_C,mul_assoc]
    exact (hq (ih _ lt q rfl ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr nc)))).elim

/-- Distinct rational points in a finite affine fibre bound the actual
extension degree over every ground field, including finite fields. -/
theorem fibre_card_le_rank_any_field {m : ℕ} (pt : Fin m → W.Point)
    (inj : Function.Injective pt) (nz : ∀ j,pt j≠0) (F : W.FunctionField) (r : K)
    (vals : ∀ j, HasFiniteValue W F r (pt j)) (nc : F≠algebraMap K W.FunctionField r) :
    (m:Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField := by
  obtain ⟨X,res⟩ := fibre_residue_basis W pt inj nz
  have hi := independent_residue_lifts W F r pt vals nc (fun i => algebraMap _ _ (X i)) res
  simpa using hi.cardinal_lift_le_rank

end OrbitSeven
