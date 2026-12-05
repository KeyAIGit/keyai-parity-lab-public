import KeyaiFormal.OrbitSeven.EqualSumNecessity
import KeyaiFormal.OrbitSeven.EqualSumWitness
import KeyaiFormal.OrbitSeven.ExtendFibres

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.PrescribedDivisors
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- Attainment of the fibre-cardinality polar length is equivalent to equality
of the marked sums, also over fields with finitely many rational points. -/
theorem sharp_polar_length_iff {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) :
    (∃ F : W.FunctionField, BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F (Fintype.card ι)) ↔ ∑ i,a i=∑ i,b i := by
  constructor
  · rintro ⟨F,p,r⟩
    exact sums_eq_of_sharp_polar_length W h₁ h₂ h₃ a b ai bi az bz F r p
  · intro h
    obtain ⟨F,p,r,_⟩ := equal_sum_sharp_witness W h₁ h₂ h₃ a b ai bi az bz dis h
    exact ⟨F,p,r⟩

/-- A supply of rational points outside 4m+2 exclusions suffices for the
sharp affine polar-length law. -/
theorem polar_length_minimum_of_avoid {m : ℕ} [NeZero m]
    (avoid : ∀ S : Finset W.Point, S.card ≤ 4*m+2 → ∃ u, u ∉ S) (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
    (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d := by
  classical
  constructor
  · rintro ⟨F,k,hv,hr,kd⟩
    have hne : F ≠ 1 := by
      intro he
      have h := hv.2 (0 : Fin m)
      rw [he,← map_one (algebraMap K W.FunctionField)] at h
      cases e : b (0 : Fin m) with
      | zero => exact bz _ e
      | some _ _ p =>
        rw [e] at h
        have bad := finite_value_unique W h (at_const W p (1:K))
        norm_num at bad
    have low := free_length_lower W h₁ h₂ h₃ a ai az F k hr hne hv.1
    rw [Fintype.card_fin] at low
    split_ifs with sums
    · omega
    · by_contra! hbad
      have eq : k = Fintype.card (Fin m) := by simpa using (show k=m by omega)
      exact sums (sums_eq_of_sharp_polar_length W h₁ h₂ h₃ a b ai bi az bz F (eq ▸ hr) hv)
  · split_ifs with sums
    · intro low
      obtain ⟨F,v,r,_⟩ := equal_sum_sharp_witness W h₁ h₂ h₃ a b ai bi az bz dis sums
      exact ⟨F,m,v,by simpa using r,low⟩
    · intro low
      obtain ⟨u,v,au,bv,anu,bnv,dis',sums'⟩ := extend_unequal_sums_of_avoid avoid a b ai bi az bz dis sums
      obtain ⟨F,h,r,_⟩ := equal_sum_sharp_witness W h₁ h₂ h₃ _ _ au bv anu bnv dis' sums'
      exact ⟨F,m+1,⟨fun i => h.1 i.succ,fun i => h.2 i.succ⟩,by simpa using r,low⟩

/-- With infinitely many rational points, the exact least polar length is m for
equal sums and m+1 otherwise. The function is regular at infinity. -/
theorem polar_length_minimum [Infinite W.Point] {m : ℕ} [NeZero m] (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
    (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d :=
  polar_length_minimum_of_avoid W h₁ h₂ h₃ (fun S _ => Infinite.exists_notMem_finset S)
    a b ai bi az bz dis d

/-- The same classification holds for finite rational-point groups of
cardinality strictly larger than 4m+2, over any characteristic-zero base field. -/
theorem polar_length_minimum_of_card [Fintype W.Point] {m : ℕ} [NeZero m]
    (hc : 4*m+2 < Fintype.card W.Point) (a b : Fin m → W.Point)
    (ai : Function.Injective a) (bi : Function.Injective b) (az : ∀ i, a i ≠ 0)
    (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b)) (d : ℕ) :
    (∃ (F : W.FunctionField) (k : ℕ), BalancedFibres.Prescribes W a b F ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F k ∧ k ≤ d) ↔
    (if ∑ i,a i=∑ i,b i then m else m+1) ≤ d := by
  apply polar_length_minimum_of_avoid W h₁ h₂ h₃ _ a b ai bi az bz dis d
  intro S hS
  by_contra! h
  have eq : S=Finset.univ := Finset.eq_univ_of_forall h
  rw [eq,Finset.card_univ] at hS
  omega

end OrbitSeven.PrescribedDivisors
