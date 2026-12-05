import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace OrbitSeven
variable {A : Type*} [AddCommGroup A]

/-- At most 4m+2 forbidden choices occur when extending two disjoint
lists of size m to disjoint lists with equal sums. -/
theorem extend_unequal_sums_of_avoid {m : ℕ}
    (avoid : ∀ S : Finset A, S.card ≤ 4*m+2 → ∃ u, u ∉ S) (a b : Fin m → A)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b))
    (dif : ∑ i, a i ≠ ∑ i, b i) :
    ∃ u v : A, Function.Injective (Fin.cons (α := fun _ => A) u a) ∧ Function.Injective (Fin.cons (α := fun _ => A) v b) ∧
      (∀ i, Fin.cons (α := fun _ => A) u a i ≠ 0) ∧ (∀ i, Fin.cons (α := fun _ => A) v b i ≠ 0) ∧
      Disjoint (Set.range (Fin.cons (α := fun _ => A) u a)) (Set.range (Fin.cons (α := fun _ => A) v b)) ∧
      ∑ i, Fin.cons (α := fun _ => A) u a i = ∑ i, Fin.cons (α := fun _ => A) v b i := by
  classical
  let δ := (∑ i, a i) - ∑ i, b i
  have d0 : δ ≠ 0 := sub_ne_zero.mpr dif
  let S := insert 0 ((Finset.univ.image a) ∪ (Finset.univ.image b))
  have ha : (Finset.univ.image a).card ≤ m := by simpa using (Finset.card_image_le (f:=a) (s:=Finset.univ))
  have hb : (Finset.univ.image b).card ≤ m := by simpa using (Finset.card_image_le (f:=b) (s:=Finset.univ))
  have hs : S.card ≤ 2*m+1 := by
    have h₁ := Finset.card_union_le (Finset.univ.image a) (Finset.univ.image b)
    have h₂ := Finset.card_insert_le 0 ((Finset.univ.image a) ∪ (Finset.univ.image b))
    dsimp only [S]
    omega
  have hsize := Finset.card_union_le S (S.image (fun w => w-δ))
  have image_le := Finset.card_image_le (f:=fun w => w-δ) (s:=S)
  obtain ⟨u,hu⟩ := avoid (S ∪ S.image (fun w => w-δ)) (by omega)
  have hU : u ∉ S := fun h => hu (Finset.mem_union_left _ h)
  have hV : u+δ ∉ S := by
    intro h
    exact hu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩))
  have safe (w : A) (h : w ∉ S) : w ≠ 0 ∧ w ∉ Set.range a ∧ w ∉ Set.range b := by
    simpa [S, not_or] using h
  obtain ⟨u0,ua,ub⟩ := safe _ hU
  obtain ⟨v0,va,vb⟩ := safe _ hV
  have uv : u ≠ u+δ := fun h => d0 (add_left_cancel (b:=δ) (c:=0) (h.symm.trans (add_zero u).symm))
  refine ⟨u,u+δ,?_,?_,?_,?_,?_,?_⟩
  · exact Fin.cons_injective_iff.mpr ⟨ua,ai⟩
  · exact Fin.cons_injective_iff.mpr ⟨vb,bi⟩
  · exact Fin.cases u0 az
  · exact Fin.cases v0 bz
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact uv h.symm
    · exact ub ⟨_,h⟩
    · exact va ⟨_,h.symm⟩
    · exact Set.disjoint_left.mp dis ⟨_,rfl⟩ ⟨_,h⟩
  · simp [Fin.sum_univ_succ,δ]
    abel

/-- In an infinite abelian group two finite disjoint lists with unequal sums
can be extended by one term each to disjoint lists with equal sums. -/
theorem extend_unequal_sums [Infinite A] {m : ℕ} (a b : Fin m → A)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b))
    (dif : ∑ i, a i ≠ ∑ i, b i) :
    ∃ u v : A, Function.Injective (Fin.cons (α := fun _ => A) u a) ∧ Function.Injective (Fin.cons (α := fun _ => A) v b) ∧
      (∀ i, Fin.cons (α := fun _ => A) u a i ≠ 0) ∧ (∀ i, Fin.cons (α := fun _ => A) v b i ≠ 0) ∧
      Disjoint (Set.range (Fin.cons (α := fun _ => A) u a)) (Set.range (Fin.cons (α := fun _ => A) v b)) ∧
      ∑ i, Fin.cons (α := fun _ => A) u a i = ∑ i, Fin.cons (α := fun _ => A) v b i :=
  extend_unequal_sums_of_avoid (fun S _ => Infinite.exists_notMem_finset S) a b ai bi az bz dis dif

end OrbitSeven
