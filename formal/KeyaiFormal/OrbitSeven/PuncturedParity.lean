import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace OrbitSeven.PuncturedParity
variable {A : Type*} [AddCommGroup A] (G : A)

def oddPoint {m : ℕ} (i : Fin m) : A := (2*i.val+1) • G
def evenPoint {m : ℕ} (i : Fin m) : A := (2*i.val+2) • G

private theorem canonical_inj {m : ℕ} (hp : addOrderOf G=2*m+1)
    {k l : ℕ} (hk : k<2*m+1) (hl : l<2*m+1) :
    k • G=l • G ↔ k=l := by simp only [nsmul_inj_mod,hp,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl]

/-- The character-like alternation is defined on the canonical nonzero
indices. Each marked point belongs to its prescribed parity list exactly
according to the parity of its unique index. -/
theorem canonical_mem {m : ℕ} (hp : addOrderOf G=2*m+1) {k : ℕ} (hk : 0<k) (hu : k<2*m+1) :
    (k • G ∈ Set.range (oddPoint G : Fin m → A) ↔ k%2=1) ∧
    (k • G ∈ Set.range (evenPoint G : Fin m → A) ↔ k%2=0) := by
  constructor
  · constructor
    · rintro ⟨j,hj⟩
      have c := (canonical_inj G hp (k:=2*j.val+1) (by omega) hu).mp hj
      omega
    · intro h
      refine ⟨⟨k/2,by omega⟩,?_⟩
      exact congrArg (· • G) (show 2*(k/2)+1=k by omega)
  · constructor
    · rintro ⟨j,hj⟩
      have c := (canonical_inj G hp (k:=2*j.val+2) (by omega) hu).mp hj
      omega
    · intro h
      refine ⟨⟨k/2-1,by omega⟩,?_⟩
      exact congrArg (· • G) (show 2*(k/2-1)+2=k by omega)

/-- The difference of the two sums, with the even list first, is mG. -/
theorem sum_even_sub_odd (m : ℕ) :
    (∑ j : Fin m, evenPoint G j) - ∑ j : Fin m, oddPoint G j = m • G := by
  have h (i : Fin m) : evenPoint G i = oddPoint G i + G := by
    exact succ_nsmul G _
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  abel

theorem punctured_families {m : ℕ} (hp : addOrderOf G=2*m+1) (hm : 0<m) :
    Function.Injective (evenPoint G : Fin m → A) ∧ Function.Injective (oddPoint G : Fin m → A) ∧
    (∀ j : Fin m, evenPoint G j ≠ 0) ∧ (∀ j : Fin m, oddPoint G j ≠ 0) ∧
    Disjoint (Set.range (evenPoint G : Fin m → A)) (Set.range (oddPoint G : Fin m → A)) ∧
    (∑ j : Fin m, evenPoint G j) ≠ ∑ j : Fin m, oddPoint G j := by
  have nz {k : ℕ} (lo : 0<k) (hi : k<2*m+1) : k • G ≠ 0 := by
    intro he
    have bad := (canonical_inj G hp hi (l:=0) (by omega)).mp (he.trans (zero_nsmul G).symm)
    omega
  refine ⟨?_,?_,fun j => nz (k:=2*j.val+2) (by omega) (by omega),
    fun j => nz (k:=2*j.val+1) (by omega) (by omega),?_,?_⟩
  · intro i j e
    have he := (canonical_inj G hp (k:=2*i.val+2) (l:=2*j.val+2) (by omega) (by omega)).mp e
    exact Fin.ext (by omega)
  · intro i j e
    have he := (canonical_inj G hp (k:=2*i.val+1) (l:=2*j.val+1) (by omega) (by omega)).mp e
    exact Fin.ext (by omega)
  · apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have he := (canonical_inj G hp (k:=2*j.val+1) (l:=2*i.val+2) (by omega) (by omega)).mp h
    omega
  · intro he
    have h := sum_even_sub_odd G m
    rw [he,sub_self] at h
    exact nz hm (by omega) h.symm

/-- Every nonzero point of the cyclic subgroup occurs on exactly one
of the two lists. The identity is excluded even when the ambient group is larger. -/
theorem range_union {m : ℕ} (hp : addOrderOf G=2*m+1) (hm : 0<m) :
    Set.range (evenPoint G : Fin m → A) ∪ Set.range (oddPoint G : Fin m → A) =
      (AddSubgroup.zmultiples G : Set A) \ {0} := by
  classical
  obtain ⟨_,_,en,on',_,_⟩ := punctured_families G hp hm
  ext Q
  constructor
  · rintro (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨(AddSubgroup.zmultiples G).nsmul_mem (AddSubgroup.mem_zmultiples G) _,en j⟩
    · exact ⟨(AddSubgroup.zmultiples G).nsmul_mem (AddSubgroup.mem_zmultiples G) _,on' j⟩
  · rintro ⟨hq,nq⟩
    have ord : IsOfFinAddOrder G := addOrderOf_pos_iff.mp (hp ▸ by omega)
    rcases Finset.mem_image.mp (ord.mem_zmultiples_iff_mem_range_addOrderOf.mp hq) with ⟨k,hk,rfl⟩
    have hi := Finset.mem_range.mp hk
    rw [hp] at hi
    have lo : 0<k := by
      by_contra! ez
      have ek : k=0 := by omega
      exact nq (by simp [ek])
    have ⟨o,e⟩ := canonical_mem G hp lo hi
    rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
    · exact Or.inl (e.mpr h)
    · exact Or.inr (o.mpr h)

end OrbitSeven.PuncturedParity
