import KeyaiFormal.OrbitSeven.ExtendFibres

namespace OrbitSeven
variable {A : Type*} [AddCommGroup A]

/-- With multiplicities permitted within each individual list, two unequal sums
can always be balanced by adding one term to each list. The two supports
remain disjoint. This works in finite as well as infinite abelian groups. -/
theorem extend_unequal_sums_with_multiplicity {m : ℕ} (a b : Fin m → A)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i,b i≠0) (dis : Disjoint (Set.range a) (Set.range b))
    (dif : ∑ i,a i ≠ ∑ i,b i) :
    ∃ u v : A,
      Disjoint (Set.range (Fin.cons (α:=fun _ => A) u a)) (Set.range (Fin.cons (α:=fun _ => A) v b)) ∧
      ∑ i, Fin.cons (α:=fun _ => A) u a i = ∑ i, Fin.cons (α:=fun _ => A) v b i := by
  classical
  let δ := (∑ i,a i) - ∑ i,b i
  have d0 : δ ≠ 0 := sub_ne_zero.mpr dif
  let T := Finset.univ.image a
  let S := Finset.univ.image b
  have hT : T.card=m := by simp [T, Finset.card_image_of_injective _ ai]
  have hS : S.card=m := by simp [S, Finset.card_image_of_injective _ bi]
  have d : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy
    exact Set.disjoint_left.mp dis (Set.mem_range_self _) ⟨j,he⟩
  have z : (0:A) ∉ T ∪ S := by
    simp only [T,S,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,not_or,not_exists]
    exact ⟨az,bz⟩
  let U := insert 0 (T ∪ S)
  let bad := S ∪ T.image (fun t => t-δ)
  have hu : U.card = 2*m+1 := by
    rw [show U=insert 0 (T∪S) from rfl,Finset.card_insert_of_notMem z,Finset.card_union_of_disjoint d,hT,hS]
    omega
  have hb : bad.card ≤ 2*m := by
    have h := Finset.card_union_le S (T.image fun t => t-δ)
    have i := Finset.card_image_le (f:=fun t => t-δ) (s:=T)
    change (S ∪ T.image (fun t => t-δ)).card ≤ 2*m
    omega
  have nsub : ¬ U ⊆ bad := fun h => by have e := Finset.card_le_card h; omega
  obtain ⟨u,_,no⟩ := Finset.not_subset.mp nsub
  have ub : u ∉ Set.range b := by
    rintro ⟨j,rfl⟩
    exact no (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ j,rfl⟩))
  have va : u+δ ∉ Set.range a := by
    rintro ⟨j,h⟩
    apply no
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨a j,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,by rw [h,add_sub_cancel_right]⟩
  have uv : u≠u+δ := fun h => d0 (add_left_cancel (b:=δ) (c:=0) (h.symm.trans (add_zero u).symm))
  refine ⟨u,u+δ,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact uv h.symm
    · exact ub ⟨_,h⟩
    · exact va ⟨_,h.symm⟩
    · exact Set.disjoint_left.mp dis ⟨_,rfl⟩ ⟨_,h⟩
  · simp [Fin.sum_univ_succ,δ]
    abel

end OrbitSeven
