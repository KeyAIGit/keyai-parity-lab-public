import KeyaiFormal.OrbitSeven.PrimeCosetMinimum

/-! A sharp interpolation theorem for two disjoint zero-sum sets. Its
application to multiplicative cosets does not require subgroup index two. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
namespace OrbitSeven.BalancedFibres
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] (W : Affine K)

def Prescribes {ι : Type*} (a b : ι → W.Point) (F : W.FunctionField) : Prop :=
  (∀ i,HasFiniteValue W F 1 (a i)) ∧ (∀ i,HasFiniteValue W F (-1) (b i))

private theorem nonconstant {ι : Type*} [Nonempty ι] {a b : ι → W.Point} {F : W.FunctionField}
    (hf : Prescribes W a b F) : F ≠ algebraMap K W.FunctionField 1 := by
  intro h
  let i := Classical.choice (inferInstance : Nonempty ι)
  have h' := hf.2 i
  rw [h] at h'
  cases e : b i with
  | zero => rw [e] at h'; exact h'.elim
  | some x y p =>
    rw [e] at h'
    have bad := finite_value_unique W h' (at_const W p (1:K))
    norm_num at bad

omit [CharZero K] in
private theorem value_of_ratio {Q : W.Point} (hQ : Q≠0) (u v : W.CoordinateRing) (c : K)
    (val : ∀ {x y} (p : W.Nonsingular x y), Q = .some x y p →
      evalPoint W p.1 v ≠ 0 ∧ evalPoint W p.1 u = c*evalPoint W p.1 v) :
    HasFiniteValue W (algebraMap _ _ u / algebraMap _ W.FunctionField v) c Q := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y p => exact ratio_value W c u v (val p rfl).2 (val p rfl).1

variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

include h₁ h₂ h₃ in
/-- For two disjoint nonempty finite sets of the same size, each summing to
O, the minimum field-extension degree of a rational separator is their size. -/
theorem zero_sum_minimum {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → W.Point) (ai : Function.Injective a) (bi : Function.Injective b)
    (az : ∀ i, a i ≠ 0) (bz : ∀ i, b i ≠ 0) (dis : Disjoint (Set.range a) (Set.range b))
    (sa : ∑ i,a i=0) (sb : ∑ i,b i=0) (d : ℕ) :
    (∃ F : W.FunctionField, Prescribes W a b F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
    Fintype.card ι ≤ d := by
  classical
  let m := Fintype.card ι
  constructor
  · rintro ⟨F,v,h⟩
    let e := (Fintype.equivFin ι).symm
    have hl := fibre_card_le_rank W (fun i => a (e i)) (ai.comp e.injective) (fun i => az _)
      F 1 (fun i => v.1 _) (nonconstant W v)
    exact_mod_cast hl.trans h
  · intro hm
    obtain ⟨u,_,hu,du⟩ := section_of_zero_sum W b bi bz sb
    obtain ⟨v,_,hv,dv⟩ := section_of_zero_sum W a ai az sa
    let i := Classical.choice (inferInstance : Nonempty ι)
    let f := u-v
    let g := u+v
    have obs₁ (i : ι) {x y} (p : W.Nonsingular x y) (eq : a i=.some x y p) :
        evalPoint W p.1 g ≠ 0 ∧ evalPoint W p.1 f = 1*evalPoint W p.1 g := by
      have hA : (.some x y p : W.Point) ∈ Set.range a := ⟨i,eq⟩
      have h₀ := (section_vanishes_iff W a az hv p).mpr hA
      have h₁' := mt (section_vanishes_iff W b bz hu p).mp (Set.disjoint_left.mp dis hA)
      simp only [f,g,map_add,map_sub,h₀,add_zero,sub_zero,one_mul]
      exact ⟨h₁',trivial⟩
    have obs₂ (i : ι) {x y} (p : W.Nonsingular x y) (eq : b i=.some x y p) :
        evalPoint W p.1 g ≠ 0 ∧ evalPoint W p.1 f = -1*evalPoint W p.1 g := by
      have hB : (.some x y p : W.Point) ∈ Set.range b := ⟨i,eq⟩
      have h₀ := (section_vanishes_iff W b bz hu p).mpr hB
      have h₁' := mt (section_vanishes_iff W a az hv p).mp (Set.disjoint_left.mp dis.symm hB)
      simp only [f,g,map_add,map_sub,h₀,zero_add,zero_sub,neg_one_mul]
      exact ⟨h₁',trivial⟩
    let F := algebraMap _ _ f / algebraMap _ W.FunctionField g
    have hvals : Prescribes W a b F :=
      ⟨fun j => value_of_ratio W (az j) f g 1 (obs₁ j),
       fun j => value_of_ratio W (bz j) f g (-1) (obs₂ j)⟩
    have hg : g≠0 := by
      intro eg
      cases e : a i with
      | zero => exact az i e
      | some x y p => exact (obs₁ i p e).1 (eg ▸ map_zero _)
    have ht := FreeFibreLower.transcendental_of_value W F 1 (a i) (hvals.1 _) (nonconstant W hvals)
    obtain ⟨uB,vB,_⟩ := norm_degree_sum_or_sub W h₁ h₂ h₃ u v Fintype.card_pos du dv
    exact ⟨F,hvals,(PoleGrowth.rank_ratio_le W h₁ h₂ h₃ hg m vB uB ht).trans (by exact_mod_cast hm)⟩

private theorem coset_additive_sum {q : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ)
    [Fintype H] [Nontrivial H] (c : (ZMod q)ˣ) :
    ∑ u : H, (c : ZMod q)*((u : (ZMod q)ˣ) : ZMod q) = 0 := by
  obtain ⟨v,hv⟩ := exists_ne (1:H)
  let S := ∑ u : H, ((u : (ZMod q)ˣ) : ZMod q)
  have hfix : ((v : (ZMod q)ˣ) : ZMod q)*S = S := by
    dsimp only [S]; rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft v) (fun u : H => ((u : (ZMod q)ˣ) : ZMod q))
  have hs : S=0 := by
    apply (mul_eq_zero.mp (show (((v : (ZMod q)ˣ) : ZMod q)-1)*S=0 by
      rw [sub_mul,hfix,one_mul,sub_self])).resolve_left
    exact sub_ne_zero.mpr fun he => hv (Subtype.ext (Units.ext he))
  rw [←Finset.mul_sum,show ∑ u : H, ((u : (ZMod q)ˣ) : ZMod q) = 0 from hs,mul_zero]

include h₁ h₂ h₃ in
/-- Any two distinct cosets of any nontrivial multiplicative subgroup modulo
a prime have the same exact minimum, the cardinality of the subgroup. -/
theorem two_cosets_minimum {q : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ)
    [Nontrivial H] (c e : (ZMod q)ˣ) (hd : c⁻¹*e ∉ H) (P : W.Point) (hp : addOrderOf P=q)
    (d : ℕ) :
    (∃ F : W.FunctionField, separatesCosets W H c e P F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
      Nat.card H ≤ d := by
  classical
  letI := Fintype.ofFinite H
  have hs (b : (ZMod q)ˣ) : ∑ i : H, cosetPoint H b P i = 0 := by
    have killed : q • P = 0 := hp ▸ addOrderOf_nsmul_eq_zero P
    simpa only [map_sum,markHom_apply_val,cosetPoint,map_zero] using
      congrArg (markHom P killed) (coset_additive_sum H b)
  have same (F : W.FunctionField) : separatesCosets W H c e P F ↔
      Prescribes W (cosetPoint H c P) (cosetPoint H e P) F := by
    simp only [separatesCosets,Prescribes,Set.forall_mem_range]
  simp_rw [same]
  rw [Nat.card_eq_fintype_card]
  exact zero_sum_minimum W h₁ h₂ h₃ _ _ (cosetPoint_injective H c P hp)
    (cosetPoint_injective H e P hp) (cosetPoint_ne_zero H c P hp) (cosetPoint_ne_zero H e P hp)
    (cosetPoint_disjoint H c e hd P hp) (hs c) (hs e) d

end OrbitSeven.BalancedFibres
