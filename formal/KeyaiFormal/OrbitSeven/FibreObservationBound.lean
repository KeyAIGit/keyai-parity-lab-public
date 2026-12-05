import KeyaiFormal.OrbitSeven.FiniteFieldFibre
import KeyaiFormal.OrbitSeven.PuncturedParity

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.FibreObservation
open FreePole PuncturedParity
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- Number of successes on a prescribed list bearing a single bit label. -/
def hits {m : ℕ} (a : Fin m → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun j => a j = b)).card

private theorem card_bound {m : ℕ} (p : Fin m → W.Point) (pi : Function.Injective p)
    (pz : ∀ j, p j ≠ 0) (S : Finset (Fin m)) (H : W.FunctionField) (r : K)
    (hn : H ≠ algebraMap K W.FunctionField r) (d : ℕ)
    (hd : Module.rank (IntermediateField.adjoin K {H}) W.FunctionField ≤ (d : Cardinal))
    (hv : ∀ j ∈ S, HasFiniteValue W H r (p j)) : S.card ≤ d := by
  let e := S.equivFin.symm
  let f (j : Fin S.card) := p (e j)
  have hi : Function.Injective f := pi.comp (Subtype.val_injective.comp e.injective)
  have h := fibre_card_le_rank_any_field W f hi (fun i => pz _) H r
    (fun i => hv _ (e i).property) hn
  exact Nat.cast_le.mp (h.trans hd)

/-- A tuple of fixed rational equality flags, followed by any Boolean decoder.
Only the Boolean tests are visible to the decoder. At affine marks, a flag
is true exactly when the function has the specified finite value, so a pole
gives false. Any constant function needs no degree budget.
Even positive representatives carry false, odd representatives true.
The second bound allows an independent arbitrary prediction at the origin. -/
theorem canonical_equality_flags_bound {ι : Type*} [Fintype ι]
    (G : W.Point) (m : ℕ) (hm : 0 < m) (order : addOrderOf G = 2*m+1)
    (H : ι → W.FunctionField) (r : ι → K) (d : ι → ℕ)
    (deg : ∀ i, (∀ c : K, H i ≠ algebraMap K W.FunctionField c) →
      Module.rank (IntermediateField.adjoin K {H i}) W.FunctionField ≤ (d i : Cardinal))
    (flag : W.Point → ι → Bool)
    (hflag : ∀ P, P ≠ 0 → ∀ i, flag P i = true ↔ HasFiniteValue W (H i) (r i) P)
    (decode : (ι → Bool) → Bool) (atOrigin : Bool) :
    let evenHits := hits (fun j : Fin m => decode (flag (evenPoint G j))) false
    let oddHits := hits (fun j : Fin m => decode (flag (oddPoint G j))) true
    evenHits + oddHits ≤ m + ∑ i, d i ∧
    evenHits + oddHits + (if atOrigin = false then 1 else 0) ≤ m + 1 + ∑ i, d i := by
  classical
  let base (i : ι) : Bool := decide (H i = algebraMap K W.FunctionField (r i))
  have divergent (p : Fin m → W.Point) (pi : Function.Injective p) (pz : ∀ j, p j ≠ 0)
      (b : Bool) (diff : decode base ≠ b) :
      hits (fun j => decode (flag (p j))) b ≤ ∑ i, d i := by
    let S (i : ι) := Finset.univ.filter (fun j : Fin m => flag (p j) i ≠ base i)
    have card (i : ι) : (S i).card ≤ d i := by
      by_cases constant : ∃ c : K, H i = algebraMap K W.FunctionField c
      · obtain ⟨c,eq⟩ := constant
        have fixed (j : Fin m) : flag (p j) i = base i := by
          have val : HasFiniteValue W (H i) c (p j) := by
            rw [eq]
            cases e : p j with
            | zero => exact (pz j e).elim
            | some x y hp => exact at_const W hp c
          by_cases matchr : c = r i
          · have eqr := eq.trans (congrArg (algebraMap K W.FunctionField) matchr)
            simpa [base,eqr] using (hflag _ (pz j) i).mpr (matchr ▸ val)
          · have eqr : H i ≠ algebraMap K W.FunctionField (r i) := fun e =>
              matchr ((algebraMap K W.FunctionField).injective (eq.symm.trans e))
            have nope : flag (p j) i ≠ true := by
              intro ht
              have other := (hflag _ (pz j) i).mp ht
              cases e : p j with
              | zero => exact pz j e
              | some x y hp => exact matchr (finite_value_unique W (e ▸ val) (e ▸ other))
            cases h : flag (p j) i <;> simp_all [base]
        have empty : S i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j h =>
          (Finset.mem_filter.mp h).2 (fixed j))
        simp [empty]
      · have nc (c : K) : H i ≠ algebraMap K W.FunctionField c := fun e => constant ⟨c,e⟩
        have eq := nc (r i)
        apply card_bound W p pi pz (S i) (H i) (r i) eq (d i) (deg i nc)
        intro j hj
        have ne := (Finset.mem_filter.mp hj).2
        have nf : flag (p j) i ≠ false := by simpa [base,eq] using ne
        exact (hflag _ (pz j) i).mp (by cases v : flag (p j) i <;> simp_all)
    have sub : Finset.univ.filter (fun j => decode (flag (p j)) = b) ⊆
        Finset.univ.biUnion S := by
      intro j h
      have neq : flag (p j) ≠ base := fun e => diff (e ▸ (Finset.mem_filter.mp h).2)
      obtain ⟨i,hi⟩ := Function.ne_iff.mp neq
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => card i)))
  have any (a : Fin m → Bool) (b : Bool) : hits a b ≤ m := by
    simpa only [hits,Finset.card_univ,Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun j => a j=b)
  obtain ⟨ei,oi,ez,oz,_,_⟩ := punctured_families G order hm
  dsimp only
  cases h : decode base with
  | false =>
    have e := any (fun j : Fin m => decode (flag (evenPoint G j))) false
    have o := divergent (oddPoint G) oi oz true (by simp [h])
    split_ifs <;> omega
  | true =>
    have e := divergent (evenPoint G) ei ez false (by simp [h])
    have o := any (fun j : Fin m => decode (flag (oddPoint G j))) true
    split_ifs <;> omega

end OrbitSeven.FibreObservation
