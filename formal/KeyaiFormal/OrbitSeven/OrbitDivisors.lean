import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

open scoped BigOperators nonZeroDivisors
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

/-! Two multiplicative cosets and the affine principal-ideal criterion. -/

variable {q : ℕ} [Fact q.Prime]

noncomputable local instance (H : Subgroup (ZMod q)ˣ) : Fintype H := Fintype.ofFinite H

/-- Every multiplicative coset of an index-two subgroup of the nonzero residues
    has additive sum zero when the prime modulus is at least five. -/
theorem sum_coset_indices_zero (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ) (hi : H.index=2)
    (c : (ZMod q)ˣ) : ∑ u : H, ((c : ZMod q) * ((u : (ZMod q)ˣ) : ZMod q)) = 0 := by
  classical
  have hc := H.card_mul_index
  rw [hi,Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units] at hc
  haveI : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨v,hv⟩ := exists_ne (1 : H)
  have hv' : ((v : (ZMod q)ˣ) : ZMod q) ≠ 1 :=
    fun e => hv (Subtype.ext (Units.ext e))
  let S := ∑ u : H, ((u : (ZMod q)ˣ) : ZMod q)
  have hfix : ((v : (ZMod q)ˣ) : ZMod q) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Equiv.sum_comp (Equiv.mulLeft v) (fun u : H => ((u : (ZMod q)ˣ) : ZMod q))
  have hs : S = 0 := (mul_eq_zero.mp (show (((v : (ZMod q)ˣ) : ZMod q)-1)*S=0
    by rw [sub_mul,hfix,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hv')
  rw [← Finset.mul_sum,show (∑ u : H, ((u : (ZMod q)ˣ) : ZMod q)) = 0 from hs,mul_zero]

variable {A : Type*} [AddCommGroup A]

/-- The map sending a residue to the corresponding multiple of a point killed by q. -/
noncomputable def markHom {n : ℕ} (P : A) (hp : n • P = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A P,by simpa using hp⟩

theorem markHom_apply_val {n : ℕ} (P : A) (hp : n • P = 0) (u : ZMod n) [NeZero n] :
    markHom P hp u = u.val • P := by
  have h := ZMod.lift_coe n (⟨zmultiplesHom A P,by simpa using hp⟩ :
    {f : ℤ →+ A // f n = 0}) (u.val : ℤ)
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,zmultiplesHom_apply,natCast_zsmul,markHom] using h

/-- Summing points labelled by the coset means adding the actual canonical
    scalar multiples in the ambient group. -/
theorem sum_coset_points_zero (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ) (hi : H.index=2)
    (c : (ZMod q)ˣ) (P : A) (hp : addOrderOf P=q) :
    ∑ u : H, ((c : ZMod q)*((u : (ZMod q)ˣ) : ZMod q)).val • P = 0 := by
  have hqP : q • P = 0 := hp ▸ addOrderOf_nsmul_eq_zero P
  simpa only [map_sum,markHom_apply_val,map_zero] using
    congrArg (markHom P hqP) (sum_coset_indices_zero hq H hi c)

/-- Scalar multiplication along a coset, indexed without repetitions. -/
def cosetPoint (H : Subgroup (ZMod q)ˣ) (c : (ZMod q)ˣ) (P : A) (u : H) : A :=
  ((c : ZMod q)*((u : (ZMod q)ˣ) : ZMod q)).val • P

private theorem mark_val_injective (P : A) (hp : addOrderOf P=q) :
    Function.Injective (fun r : ZMod q => r.val • P) := by
  intro r s he
  apply ZMod.val_injective
  simpa only [nsmul_inj_mod,hp,Nat.mod_eq_of_lt r.val_lt,Nat.mod_eq_of_lt s.val_lt] using he

theorem cosetPoint_injective (H : Subgroup (ZMod q)ˣ) (c : (ZMod q)ˣ) (P : A)
    (hp : addOrderOf P=q) : Function.Injective (cosetPoint H c P) := by
  intro u v h
  apply Subtype.ext
  apply Units.ext
  exact mul_left_cancel₀ c.ne_zero (mark_val_injective P hp h)

theorem cosetPoint_ne_zero (H : Subgroup (ZMod q)ˣ) (c : (ZMod q)ˣ) (P : A)
    (hp : addOrderOf P=q) (u : H) : cosetPoint H c P u ≠ 0 := by
  intro h
  exact (mul_ne_zero c.ne_zero (u : (ZMod q)ˣ).ne_zero)
    (mark_val_injective P hp (show ((c : ZMod q)*((u : (ZMod q)ˣ) : ZMod q)).val • P =
        (0 : ZMod q).val • P by simpa only [cosetPoint,ZMod.val_zero,zero_nsmul] using h))

/-- Representatives in distinct multiplicative cosets yield disjoint point sets. -/
theorem cosetPoint_disjoint (H : Subgroup (ZMod q)ˣ) (c d : (ZMod q)ˣ) (hd : c⁻¹*d ∉ H)
    (P : A) (hp : addOrderOf P=q) :
    Disjoint (Set.range (cosetPoint H c P)) (Set.range (cosetPoint H d P)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  apply hd
  have heq : d * (v : (ZMod q)ˣ) = c * (u : (ZMod q)ˣ) :=
    Units.ext (mark_val_injective P hp hv)
  have e : c⁻¹*d = (u : (ZMod q)ˣ)*(v : (ZMod q)ˣ)⁻¹ := by
    calc
      _ = c⁻¹ * (d*v) * (v : (ZMod q)ˣ)⁻¹ := by group
      _ = _ := by rw [heq]; group
  exact e ▸ H.mul_mem u.property (H.inv_mem v.property)

theorem cosetPoint_ncard (H : Subgroup (ZMod q)ˣ) (hi : H.index=2) (c : (ZMod q)ˣ)
    (P : A) (hp : addOrderOf P=q) :
    (Set.range (cosetPoint H c P)).ncard = (q-1)/2 := by
  rw [Set.ncard_range_of_injective (cosetPoint_injective H c P hp)]
  have h := H.card_mul_index
  rw [hi,Nat.card_eq_fintype_card (α := (ZMod q)ˣ),ZMod.card_units] at h
  omega

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- An affine point gives its invertible ideal; the identity contributes the unit ideal. -/
noncomputable def pointIdeal : W.Point → (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ
  | .zero => 1
  | .some _ _ h => CoordinateRing.XYIdeal' (W := W) h

private theorem mk_pointIdeal (P : W.Point) :
    ClassGroup.mk W.FunctionField (pointIdeal W P) = (Point.toClass P).toMul := by
  cases P with
  | zero => exact map_one _
  | some x y p => rfl

theorem class_product {ι : Type*} (s : Finset ι) (a : ι → W.Point) :
    ClassGroup.mk W.FunctionField (∏ i ∈ s, pointIdeal W (a i)) =
      (Point.toClass (∑ i ∈ s, a i)).toMul := by
  rw [map_prod,map_sum,toMul_sum]
  exact Finset.prod_congr rfl (fun i _ => mk_pointIdeal W (a i))

/-- Equal sums of points imply that the quotient of the corresponding products
    of affine point ideals is generated by a nonzero rational function. -/
theorem principal_ratio_of_sum_eq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → W.Point) (b : κ → W.Point) (h : ∑ i ∈ s, a i = ∑ j ∈ t, b j) :
    ∃ f : W.FunctionFieldˣ, (∏ j ∈ t, pointIdeal W (b j)) *
      toPrincipalIdeal W.CoordinateRing W.FunctionField f = ∏ i ∈ s, pointIdeal W (a i) := by
  apply ClassGroup.mk_eq_mk.mp
  rw [class_product,class_product,h]

/-- The affine ideal of one coset divided by that of another is principal. The
    quotient is explicitly the ideal of a unit in the function field. -/
theorem principal_ratio_cosets (hq : 5 ≤ q) (H : Subgroup (ZMod q)ˣ) (hi : H.index=2)
    (a b : (ZMod q)ˣ) (P : W.Point) (hp : addOrderOf P=q) :
    ∃ f : W.FunctionFieldˣ, (∏ j : H, pointIdeal W (cosetPoint H b P j)) *
      toPrincipalIdeal W.CoordinateRing W.FunctionField f =
        ∏ i : H, pointIdeal W (cosetPoint H a P i) := by
  apply principal_ratio_of_sum_eq
  exact (sum_coset_points_zero hq H hi a P hp).trans (sum_coset_points_zero hq H hi b P hp).symm

end OrbitSeven
