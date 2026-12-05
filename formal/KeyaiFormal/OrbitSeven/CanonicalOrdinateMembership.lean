import KeyaiFormal.OrbitSeven.OrdinateReflection
import KeyaiFormal.OrbitSeven.LargeSetParityPairs
import KeyaiFormal.OrbitSeven.PuncturedParity

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PairObservation
open PuncturedParity OrdinateReflection

/-- Reversing the odd list pairs the canonical even representatives with
their negatives. Since rev is a permutation, every odd mark occurs once. -/
theorem canonical_neg_even {A : Type*} [AddCommGroup A] (G : A) {m : ℕ}
    (order : addOrderOf G=2*m+1) (i : Fin m) : -evenPoint G i=oddPoint G i.rev := by
  have zero : (2*m+1) • G = 0 := order ▸ addOrderOf_nsmul_eq_zero G
  have idx : (2*i.val+2)+(2*i.rev.val+1)=2*m+1 := by
    change (2*i.val+2)+(2*(m-(i.val+1))+1)=2*m+1
    omega
  have h : evenPoint G i + oddPoint G i.rev=0 := by
    change _ • G + _ • G=0
    rw [←add_nsmul,idx,zero]
  exact (eq_neg_of_add_eq_zero_right h).symm

/-- Membership in an arbitrary finite set of ordinates followed by any
Boolean decoder. On all nonzero canonical representatives of order 2m+1,
success is at most m + 3 times the *one-sided* boundary under negation.
The answer at O may be specified independently. -/
theorem canonical_ordinate_membership_bound {K : Type*} [Field K] [DecidableEq K]
    (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (G : W.Point) (m : ℕ) (hm : 0<m) (order : addOrderOf G=2*m+1)
    (S : Finset K) (decode : Bool → Bool) (origin : Bool) :
    let obs (P : W.Point) := decide (ordinate W P ∈ S.image some)
    let yes := pairHits (fun i : Fin m => obs (evenPoint G i))
      (fun i : Fin m => obs (oddPoint G i.rev)) decode
    yes ≤ m + 3*(boundary S).card ∧
    yes + (if origin=false then 1 else 0) ≤ m+1+3*(boundary S).card := by
  classical
  let T := (Finset.univ.image (evenPoint G : Fin m → W.Point)) ∪
    (Finset.univ.image (oddPoint G : Fin m → W.Point))
  let obs (P : W.Point) := decide (ordinate W P ∈ S.image some)
  let E (i : Fin m) := evenPoint G i
  let N (i : Fin m) := oddPoint G i.rev
  have ne (i : Fin m) : -E i=N i := canonical_neg_even G order i
  have en (i : Fin m) : -N i=E i := by rw [←ne,neg_neg]
  obtain ⟨ei,oi,_,_,dis,_⟩ := punctured_families G order hm
  let pick (i : Fin m) := if obs (E i) then E i else N i
  have inj : Function.Injective pick := by
    intro i j h
    dsimp only [pick] at h
    split at h <;> split at h
    · exact ei h
    · exact (Set.disjoint_left.mp dis ⟨i,rfl⟩ ⟨j.rev,h.symm⟩).elim
    · exact (Set.disjoint_left.mp dis ⟨j,rfl⟩ ⟨i.rev,h⟩).elim
    · exact Fin.rev_injective (oi h)
  let D := Finset.univ.filter (fun i : Fin m => obs (E i)≠obs (N i))
  have maps : Set.MapsTo pick D (T.filter (fun P => ordinate W P ∈ S.image some ∧ ordinate W (-P) ∉ S.image some)) := by
    intro i hi
    have diff := (Finset.mem_filter.mp hi).2
    unfold pick
    by_cases inE : ordinate W (E i) ∈ S.image some
    · have outN : ordinate W (N i) ∉ S.image some := fun h => diff (by simp only [obs,inE,h,decide_true])
      simp only [obs,inE,decide_true,if_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        inE,ne i ▸ outN⟩
    · have inN : ordinate W (N i) ∈ S.image some := by
        by_contra h
        exact diff (by simp only [obs,inE,h,decide_false])
      simp only [obs,inE,decide_false,Bool.false_eq_true,if_false]
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        inN,en i ▸ inE⟩
  have dc : D.card ≤ 3*(boundary S).card := (Finset.card_le_card_of_injOn pick maps inj.injOn).trans
    (one_sided_point_bound W h₁ h₂ h₃ T S)
  have count := hits_le_pairs_add_discordant (fun i => obs (E i)) (fun i => obs (N i)) decode
  change pairHits _ _ _ ≤ Fintype.card (Fin m) + D.card at count
  rw [Fintype.card_fin] at count
  change pairHits (fun i => obs (E i)) (fun i => obs (N i)) decode ≤ _ ∧
    pairHits (fun i => obs (E i)) (fun i => obs (N i)) decode + _ ≤ _
  split_ifs <;> omega

end OrbitSeven.PairObservation
