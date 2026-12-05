import KeyaiFormal.OrbitSeven.FibreObservationBound

noncomputable section
open Classical
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.FibreObservation
open FreePole PuncturedParity

/-- A finite binary question tree with named tests and Boolean leaf labels. -/
inductive Questions (ι : Type*) where
  | leaf (answer : Bool)
  | node (test : ι) (onFalse onTrue : Questions ι)

/-- Relational certificate of a single path: its answer and the set of
distinct tests actually encountered. No observations are computed here. -/
inductive Path {ι : Type*} [DecidableEq ι] (a : ι → Bool) :
    Questions ι → Bool → Finset ι → Prop where
  | leaf (b) : Path a (.leaf b) b ∅
  | left {i l r b s} : a i = false → Path a l b s → Path a (.node i l r) b (insert i s)
  | right {i l r b s} : a i = true → Path a r b s → Path a (.node i l r) b (insert i s)

theorem path_exists {ι : Type*} [DecidableEq ι] (a : ι → Bool) (T : Questions ι) :
    ∃ b s, Path a T b s := by
  induction T with
  | leaf b => exact ⟨b,∅,.leaf _⟩
  | node i l r lI rI =>
    cases h : a i with
    | false =>
      obtain ⟨b,s,e⟩ := lI
      exact ⟨b,insert i s,.left h e⟩
    | true =>
      obtain ⟨b,s,e⟩ := rI
      exact ⟨b,insert i s,.right h e⟩

/-- Agreement on the reference path alone forces the same leaf label.
Tests on all other branches are unrestricted. -/
theorem path_agreement {ι : Type*} [DecidableEq ι] {a a' : ι → Bool}
    {T : Questions ι} {b b' : Bool} {s s' : Finset ι}
    (h : Path a T b s) (h' : Path a' T b' s') (eq : ∀ i ∈ s, a i = a' i) : b = b' := by
  induction h generalizing b' s' with
  | leaf b => cases h'; rfl
  | @left i l r b s v hx ih =>
    cases h' with
    | left _ hs => exact ih hs (fun j hj => eq j (Finset.mem_insert_of_mem hj))
    | right v' _ => have := eq i (Finset.mem_insert_self ..); simp_all
  | @right i l r b s v hx ih =>
    cases h' with
    | left v' _ => have := eq i (Finset.mem_insert_self ..); simp_all
    | right _ hs => exact ih hs (fun j hj => eq j (Finset.mem_insert_of_mem hj))

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- The generic answer to an equality question is true precisely when it
is an identity of rational functions. -/
def genericFlag {ι : Type*} (H : ι → W.FunctionField) (r : ι → K) (i : ι) : Bool :=
  decide (H i = algebraMap K W.FunctionField (r i))

private theorem exceptional_card {m : ℕ} (p : Fin m → W.Point) (pi : Function.Injective p)
    (pz : ∀ j, p j ≠ 0) (H : W.FunctionField) (r : K) (d : ℕ)
    (hd : (∀ c : K, H ≠ algebraMap K W.FunctionField c) →
      Module.rank (IntermediateField.adjoin K {H}) W.FunctionField ≤ (d : Cardinal))
    (f : Fin m → Bool) (spec : ∀ j, f j = true ↔ HasFiniteValue W H r (p j)) :
    (Finset.univ.filter (fun j => f j ≠ decide (H = algebraMap K W.FunctionField r))).card ≤ d := by
  classical
  by_cases con : ∃ c : K, H = algebraMap K W.FunctionField c
  · obtain ⟨c,rfl⟩ := con
    have values (i : Fin m) : HasFiniteValue W (algebraMap K W.FunctionField c) c (p i) := by
      cases e : p i with
      | zero => exact (pz _ e).elim
      | some x y h => exact at_const W h c
    have ir (i : Fin m) : f i = true ↔ c=r := by
      refine ⟨fun yes => ?_,fun h => (spec i).mpr (h ▸ values i)⟩
      have v := (spec i).mp yes
      cases e : p i with
      | zero => exact (pz _ e).elim
      | some x y h => exact finite_value_unique W (e ▸ values i) (e ▸ v)
    have fixed (i : Fin m) : f i = decide (algebraMap K W.FunctionField c=algebraMap K W.FunctionField r) := by
      cases h : f i
      · have eq : algebraMap K W.FunctionField c ≠ algebraMap K W.FunctionField r := fun e =>
          Bool.false_ne_true (h.symm.trans ((ir i).mpr ((algebraMap K W.FunctionField).injective e)))
        simp [eq]
      · simp [((ir i).mp h)]
    simp [fixed]
  · have nc (c : K) : H ≠ algebraMap K W.FunctionField c := fun e => con ⟨c,e⟩
    let E := Finset.univ.filter (fun j : Fin m => f j ≠ decide (H=algebraMap K W.FunctionField r))
    let e := E.equivFin.symm
    let g (j : Fin E.card) := p (e j)
    have hi : Function.Injective g := pi.comp (Subtype.val_injective.comp e.injective)
    have vals (j : Fin E.card) : HasFiniteValue W H r (g j) := by
      apply (spec _).mp
      have h := (Finset.mem_filter.mp (e j).property).2
      have nf : f (e j) ≠ false := by simpa [nc r] using h
      cases v : f (e j) <;> simp_all
    exact Nat.cast_le.mp ((fibre_card_le_rank_any_field W g hi (fun _ => pz _) H r vals (nc r)).trans (hd nc))

/-- Degree investment only on the generic path bounds all deterministic
adaptive equality trees. Repeated questions on this path are charged once.
Off-path degrees are unrestricted. Finite values equal to r yield true,
poles yield false, and the answer at the origin is independently arbitrary. -/
theorem canonical_adaptive_equality_bound {ι : Type*} [DecidableEq ι]
    (G : W.Point) (m : ℕ) (hm : 0<m) (order : addOrderOf G=2*m+1)
    (T : Questions ι) (H : ι → W.FunctionField) (r : ι → K) (d : ι → ℕ)
    (b : Bool) (s : Finset ι) (generic : Path (genericFlag W H r) T b s)
    (deg : ∀ i ∈ s, (∀ c : K, H i ≠ algebraMap K W.FunctionField c) →
      Module.rank (IntermediateField.adjoin K {H i}) W.FunctionField ≤ (d i : Cardinal))
    (flag : W.Point → ι → Bool)
    (hflag : ∀ P, P ≠ 0 → ∀ i ∈ s, flag P i = true ↔ HasFiniteValue W (H i) (r i) P)
    (ans : W.Point → Bool) (actual : ∀ P, P ≠ 0 → ∃ t, Path (flag P) T (ans P) t) :
    let yes := hits (fun j : Fin m => ans (evenPoint G j)) false +
      hits (fun j : Fin m => ans (oddPoint G j)) true
    yes ≤ m + ∑ i ∈ s, d i ∧ yes + (if ans 0=false then 1 else 0) ≤ m+1+∑ i ∈ s, d i := by
  classical
  have divergent (p : Fin m → W.Point) (pi : Function.Injective p) (pz : ∀ j, p j ≠ 0)
      (v : Bool) (bad : v ≠ b) : hits (fun j => ans (p j)) v ≤ ∑ i ∈ s, d i := by
    let E (i : ι) := Finset.univ.filter (fun j : Fin m => flag (p j) i ≠ genericFlag W H r i)
    have card (i : ι) (hi : i ∈ s) : (E i).card ≤ d i :=
      exceptional_card W p pi pz (H i) (r i) (d i) (deg i hi) _ (fun j => hflag _ (pz j) i hi)
    have sub : Finset.univ.filter (fun j => ans (p j)=v) ⊆ s.biUnion E := by
      intro j hj
      by_contra no
      have agree (i : ι) (hi : i ∈ s) : genericFlag W H r i = flag (p j) i := by
        by_contra! diff
        exact no (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm diff⟩⟩)
      obtain ⟨t,ht⟩ := actual _ (pz j)
      exact bad ((Finset.mem_filter.mp hj).2.symm.trans (path_agreement generic ht agree).symm)
    exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum card))
  have any (a : Fin m → Bool) (v : Bool) : hits a v ≤ m := by
    simpa only [hits,Finset.card_univ,Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun j => a j=v)
  obtain ⟨ei,oi,ez,oz,_,_⟩ := punctured_families G order hm
  dsimp only
  cases b with
  | false =>
    have e := any (fun j : Fin m => ans (evenPoint G j)) false
    have o := divergent (oddPoint G) oi oz true (by decide)
    split_ifs <;> omega
  | true =>
    have e := divergent (evenPoint G) ei ez false (by decide)
    have o := any (fun j : Fin m => ans (oddPoint G j)) true
    split_ifs <;> omega

end OrbitSeven.FibreObservation
