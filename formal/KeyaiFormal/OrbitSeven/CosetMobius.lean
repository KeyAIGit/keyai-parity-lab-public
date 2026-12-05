import KeyaiFormal.OrbitSeven.AffineCosetSections
import KeyaiFormal.OrbitSeven.InfinityUnit
import KeyaiFormal.OrbitSeven.FreePoleSeparator

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped BigOperators Polynomial.Bivariate
namespace OrbitSeven

variable {K : Type*} [Field K] [CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

include h₁ h₂ h₃ in
theorem natDegree_add_le (f g : W.CoordinateRing) (m : ℕ)
    (hf : (Algebra.norm K[X] f).natDegree ≤ m) (hg : (Algebra.norm K[X] g).natDegree ≤ m) :
    (Algebra.norm K[X] (f+g)).natDegree ≤ m := by
  have h := add_bounds W h₁ h₂ h₃ m
    ((pole_iff_norm_degree W h₁ h₂ h₃ f m).mpr (Polynomial.natDegree_le_iff_degree_le.mp hf))
    ((pole_iff_norm_degree W h₁ h₂ h₃ g m).mpr (Polynomial.natDegree_le_iff_degree_le.mp hg))
  exact Polynomial.natDegree_le_iff_degree_le.mpr ((pole_iff_norm_degree W h₁ h₂ h₃ _ m).mp h)

omit [CharZero K] in
theorem norm_degree_neg (f : W.CoordinateRing) :
    (Algebra.norm K[X] (-f)).natDegree = (Algebra.norm K[X] f).natDegree := by
  rw [← neg_one_mul f,map_mul]
  have hu : IsUnit (Algebra.norm K[X] (-1 : W.CoordinateRing)) :=
    IsUnit.map _ isUnit_one.neg
  by_cases hf : Algebra.norm K[X] f = 0
  · rw [hf,mul_zero]
  · rw [Polynomial.natDegree_mul hu.ne_zero hf,Polynomial.natDegree_eq_zero_of_isUnit hu,zero_add]

private theorem norm_degree_double (f : W.CoordinateRing) :
    (Algebra.norm K[X] (f+f)).natDegree = (Algebra.norm K[X] f).natDegree := by
  rw [← two_mul,map_mul]
  have ht : IsUnit (2 : W.CoordinateRing) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0)).map (algebraMap K W.CoordinateRing)
  have hu := ht.map (Algebra.norm K[X])
  by_cases hf : Algebra.norm K[X] f = 0
  · rw [hf,mul_zero]
  · rw [Polynomial.natDegree_mul hu.ne_zero hf,Polynomial.natDegree_eq_zero_of_isUnit hu,zero_add]

include h₁ h₂ h₃ in
/-- If two nonzero sections have equal positive norm degree, at least one of
    their sum and difference has that degree. Both have degree at most this value. -/
theorem norm_degree_sum_or_sub (f g : W.CoordinateRing) {m : ℕ} (hm : 0 < m)
    (hf : (Algebra.norm K[X] f).natDegree=m) (hg : (Algebra.norm K[X] g).natDegree=m) :
    (Algebra.norm K[X] (f+g)).natDegree ≤ m ∧ (Algebra.norm K[X] (f-g)).natDegree ≤ m ∧
      ((Algebra.norm K[X] (f+g)).natDegree=m ∨ (Algebra.norm K[X] (f-g)).natDegree=m) := by
  have hplus := natDegree_add_le W h₁ h₂ h₃ f g m hf.le hg.le
  have hminus : (Algebra.norm K[X] (f-g)).natDegree ≤ m := by
    rw [sub_eq_add_neg]
    exact natDegree_add_le W h₁ h₂ h₃ _ _ m hf.le ((norm_degree_neg W g).trans hg).le
  refine ⟨hplus,hminus,?_⟩
  by_contra! hh
  have h := natDegree_add_le W h₁ h₂ h₃ (f+g) (f-g) (m-1) (by omega) (by omega)
  rw [show f+g+(f-g)=f+f by abel,norm_degree_double W,hf] at h
  omega

/-- The corresponding two Möbius sections are coprime over the coordinate ring. -/
private theorem sum_sub_coprime {f g : W.CoordinateRing} (h : IsCoprime f g) :
    IsCoprime (f+g) (f-g) := by
  obtain ⟨a,b,hab⟩ := h
  let i := algebraMap K W.CoordinateRing (2:K)⁻¹
  have h2 : i+i=1 := by
    change algebraMap K W.CoordinateRing _ + algebraMap K W.CoordinateRing _ = 1
    rw [← map_add,show (2:K)⁻¹+(2:K)⁻¹=1 by norm_num,map_one]
  refine ⟨i*(a+b),i*(a-b),?_⟩
  calc
    _ = (i+i)*(a*f+b*g) := by ring
    _ = 1 := by rw [h2,hab,one_mul]

open FreePole

private theorem ratio_pole_length (a b : W.CoordinateRing) (hc : IsCoprime a b)
    (hb : b ≠ 0) (hle : (Algebra.norm K[X] a).natDegree ≤ (Algebra.norm K[X] b).natDegree) :
    RegularAtInfinityWithPoleLength W h₁ h₂ h₃
      (algebraMap _ _ a / algebraMap _ _ b) (Algebra.norm K[X] b).natDegree := by
  have hd := denominatorIdeal_reduced W hc hb
  obtain ⟨g,eg,unit⟩ := infinity_ratio_of_le_degree W h₁ h₂ h₃ hb hle
  refine ⟨?_,g,a,b,hb,unit,?_,eg⟩
  · rw [hd]
    exact finrank_quotient_span_eq_natDegree_norm (CoordinateRing.basis W) hb
  · symm
    apply div_mul_cancel₀
    simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb

/-- A reduced coordinate-ring representation, with both norm degrees bounded. -/
def BoundedFraction (F : W.FunctionField) (m : ℕ) : Prop :=
  ∃ a b : W.CoordinateRing, b ≠ 0 ∧ IsCoprime a b ∧
    (Algebra.norm K[X] a).natDegree ≤ m ∧ (Algebra.norm K[X] b).natDegree = m ∧
    F = algebraMap _ _ a / algebraMap _ _ b

variable [DecidableEq K]

/-- A function taking +1 and −1 on the two cosets, with an actual regular germ
    at the point at infinity and affine polar scheme of length (q−1)/2. -/
theorem exists_free_coset_separator_with_fraction {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ)
    (hi : H.index=2) (c e : (ZMod q)ˣ) (hd : c⁻¹*e ∉ H) (P : W.Point) (hp : addOrderOf P=q) :
    ∃ F : W.FunctionField, BoundedFraction W F ((q-1)/2) ∧
      RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F ((q-1)/2) ∧
      (∀ Q ∈ Set.range (cosetPoint H c P), HasFiniteValue W F 1 Q) ∧
      (∀ Q ∈ Set.range (cosetPoint H e P), HasFiniteValue W F (-1) Q) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  let a := cosetPoint H c P
  let b := cosetPoint H e P
  let m := (q-1)/2
  have hm : 0<m := by dsimp only [m]; omega
  have ha := cosetPoint_ne_zero H c P hp
  have hb := cosetPoint_ne_zero H e P hp
  have dis := cosetPoint_disjoint H c e hd P hp
  have hc := H.card_mul_index
  rw [hi,Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units,Nat.card_eq_fintype_card (α := H)] at hc
  have card : Fintype.card H=m := by dsimp only [m]; omega
  obtain ⟨u,_,hu,du⟩ := section_of_zero_sum W b (cosetPoint_injective H e P hp) hb
    (sum_coset_points_zero hq H hi e P hp)
  obtain ⟨v,_,hv,dv⟩ := section_of_zero_sum W a (cosetPoint_injective H c P hp) ha
    (sum_coset_points_zero hq H hi c P hp)
  have cop := sum_sub_coprime W (disjoint_sections_coprime W b a hb ha dis.symm hu hv)
  have zz {x y : K} (p : W.Nonsingular x y) :
      ((evalPoint W p.1 v = 0 ↔ (.some x y p : W.Point) ∈ Set.range a) ∧
       (evalPoint W p.1 u = 0 ↔ (.some x y p : W.Point) ∈ Set.range b)) :=
    ⟨section_vanishes_iff W a ha hv p,section_vanishes_iff W b hb hu p⟩
  have one {x y : K} (p : W.Nonsingular x y) (h : (.some x y p : W.Point) ∈ Set.range a) :
      evalPoint W p.1 (u+v) ≠ 0 ∧ evalPoint W p.1 (u-v) = evalPoint W p.1 (u+v) := by
    have h₀ := (zz p).1.mpr h
    have hu₀ := mt (zz p).2.mp (Set.disjoint_left.mp dis h)
    simpa only [map_add,map_sub,h₀,add_zero,sub_zero] using And.intro hu₀ (rfl : evalPoint W p.1 u = _)
  have minus {x y : K} (p : W.Nonsingular x y) (h : (.some x y p : W.Point) ∈ Set.range b) :
      evalPoint W p.1 (u+v) ≠ 0 ∧ evalPoint W p.1 (u-v) = -evalPoint W p.1 (u+v) := by
    have h₀ := (zz p).2.mpr h
    have hv₀ := mt (zz p).1.mp (Set.disjoint_left.mp dis.symm h)
    simpa only [map_add,map_sub,h₀,zero_add,zero_sub] using And.intro hv₀ (rfl : -evalPoint W p.1 v = _)
  have getu (f g : W.CoordinateRing) (hcop : IsCoprime f g) (dmax : (Algebra.norm K[X] g).natDegree=m)
      (dle : (Algebra.norm K[X] f).natDegree ≤ m)
      (good : ∀ {x y} (p : W.Nonsingular x y), (.some x y p : W.Point) ∈ Set.range a →
        evalPoint W p.1 g ≠ 0 ∧ evalPoint W p.1 f = evalPoint W p.1 g)
      (bad : ∀ {x y} (p : W.Nonsingular x y), (.some x y p : W.Point) ∈ Set.range b →
        evalPoint W p.1 g ≠ 0 ∧ evalPoint W p.1 f = -evalPoint W p.1 g) :
      ∃ F : W.FunctionField, BoundedFraction W F m ∧ RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F m ∧
        (∀ Q ∈ Set.range a, HasFiniteValue W F 1 Q) ∧
        (∀ Q ∈ Set.range b, HasFiniteValue W F (-1) Q) := by
    have gn : g ≠ 0 := by
      intro hg
      have hnorm : Algebra.norm K[X] g = 0 :=
        (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis W)).mpr hg
      rw [hnorm,Polynomial.natDegree_zero] at dmax
      omega
    refine ⟨_,⟨f,g,gn,hcop,dle,dmax,rfl⟩,dmax ▸ ratio_pole_length W h₁ h₂ h₃ f g hcop gn (dmax ▸ dle),?_,?_⟩
    · rintro (_ | ⟨x,y,p⟩) h
      · obtain ⟨i,hi⟩ := h
        exact (ha i hi).elim
      · obtain ⟨n,l⟩ := good p h
        exact ratio_value W 1 f g (by simpa only [one_mul] using l) n
    · rintro (_ | ⟨x,y,p⟩) h
      · obtain ⟨i,hi⟩ := h
        exact (hb i hi).elim
      · obtain ⟨n,l⟩ := bad p h
        exact ratio_value W (-1) f g (by simpa only [neg_one_mul] using l) n
  obtain ⟨pmax,mmax,hdmax|hdmax⟩ := norm_degree_sum_or_sub W h₁ h₂ h₃ u v hm (du.trans card) (dv.trans card)
  · exact getu _ _ cop.symm hdmax mmax one minus
  · apply getu _ _ cop hdmax pmax
    · intro x y p h
      obtain ⟨n,l⟩ := one p h
      exact ⟨l ▸ n,l.symm⟩
    · intro x y p h
      obtain ⟨n,l⟩ := minus p h
      exact ⟨l ▸ neg_ne_zero.mpr n,by rw [l,neg_neg]⟩

theorem exists_free_coset_separator {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ)
    (hi : H.index=2) (c e : (ZMod q)ˣ) (hd : c⁻¹*e ∉ H) (P : W.Point) (hp : addOrderOf P=q) :
    ∃ F : W.FunctionField, RegularAtInfinityWithPoleLength W h₁ h₂ h₃ F ((q-1)/2) ∧
      (∀ Q ∈ Set.range (cosetPoint H c P), HasFiniteValue W F 1 Q) ∧
      (∀ Q ∈ Set.range (cosetPoint H e P), HasFiniteValue W F (-1) Q) := by
  obtain ⟨F,_,h⟩ := exists_free_coset_separator_with_fraction W h₁ h₂ h₃ hq H hi c e hd P hp
  exact ⟨F,h⟩

end OrbitSeven
