import KeyaiFormal.OrbitSeven.PuncturedParity

namespace OrbitSeven.PuncturedParity
variable {A : Type*} [AddCommGroup A] (G : A)

/-- At the degree m+1 threshold a completely saturated positive fibre
has the identity and the m nonzero even marks. If the negative fibre
adds a residual point and its group sum agrees, that point must be mG. -/
theorem full_residual_forced {m : ℕ} {T : A}
    (balance : 0 + (∑ i : Fin m, evenPoint G i) = T + ∑ i : Fin m, oddPoint G i) :
    T=m • G := by
  rw [zero_add] at balance
  rw [←sum_even_sub_odd G m,balance,add_sub_cancel_right]

/-- For even m>0, mG already occurs among the positive marks. -/
theorem forced_residual_in_even {m : ℕ} (hm : 0<m) (heven : m%2=0) :
    m • G ∈ Set.range (evenPoint G : Fin m → A) := by
  refine ⟨⟨m/2-1,by omega⟩,?_⟩
  exact congrArg (· • G) (show 2*(m/2-1)+2=m by omega)

/-- For odd m, mG occurs among the negative marks, allowing one extra
multiplicity without an intersection of the two supports. -/
theorem forced_residual_in_odd {m : ℕ} (hodd : m%2=1) :
    m • G ∈ Set.range (oddPoint G : Fin m → A) := by
  refine ⟨⟨m/2,by omega⟩,?_⟩
  exact congrArg (· • G) (show 2*(m/2)+1=m by omega)

/-- An even m precludes disjoint support for any *balanced* pair of full
fibres at the threshold; no geometric consumption of degree is assumed here. -/
theorem full_even_obstruction {m : ℕ} (hm : 0<m) (heven : m%2=0) :
    ¬∃ T : A, Disjoint (insert 0 (Set.range (evenPoint G : Fin m → A)))
          (insert T (Set.range (oddPoint G : Fin m → A))) ∧
      0+(∑ i : Fin m,evenPoint G i)=T+∑ i : Fin m,oddPoint G i := by
  rintro ⟨T,d,balance⟩
  have hT := full_residual_forced G balance
  have mem : T ∈ Set.range (evenPoint G : Fin m → A) := hT ▸ forced_residual_in_even G hm heven
  exact Set.disjoint_left.mp d (Set.mem_insert_of_mem _ mem) (Set.mem_insert T _)

/-- With exact odd order, the balanced residual pair exists *exactly* for
odd m. The forced point is then a repeated negative point. -/
theorem full_balanced_iff_odd {m : ℕ} (hp : addOrderOf G=2*m+1) (hm : 0<m) :
    (∃ T : A, Disjoint (insert 0 (Set.range (evenPoint G : Fin m → A)))
          (insert T (Set.range (oddPoint G : Fin m → A))) ∧
      0+(∑ i : Fin m,evenPoint G i)=T+∑ i : Fin m,oddPoint G i) ↔ m%2=1 := by
  constructor
  · intro h
    by_contra! hn
    exact full_even_obstruction G hm (by omega) h
  · intro h
    obtain ⟨_,_,_,nz,dis,_⟩ := punctured_families G hp hm
    have mem := forced_residual_in_odd G h
    have n0 : (0:A) ∉ Set.range (oddPoint G : Fin m → A) := by
      rintro ⟨j,he⟩
      exact nz j he
    refine ⟨m • G,?_,?_⟩
    · rw [Set.insert_eq_of_mem mem]
      exact Set.disjoint_left.mpr (by
        intro y hy hn
        rcases Set.mem_insert_iff.mp hy with e | he
        · exact n0 (e ▸ hn)
        · exact Set.disjoint_left.mp dis he hn)
    · rw [zero_add,←sum_even_sub_odd G m]
      abel

end OrbitSeven.PuncturedParity
