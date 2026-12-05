import KeyaiFormal.OrbitSeven.AffineDegreeOne
import KeyaiFormal.OrbitSeven.ResidualSupports
import Mathlib.RingTheory.Ideal.Colon

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]

/-- A single extra unit of colength beyond a reduced rational affine
divisor corresponds to one rational point, possibly a repeated point. -/
theorem relative_length_one_point {m : ℕ} (a : Fin m → W.Point)
    (ai : Function.Injective a) (az : ∀ i, a i ≠ 0)
    (D : Ideal W.CoordinateRing) (hle : D ≤ ∏ i, pointIntegralIdeal W (a i))
    (hlen : Module.finrank K (W.CoordinateRing ⧸ D) = m+1) :
    ∃ P : W.Point, P≠0 ∧ D=(∏ i,pointIntegralIdeal W (a i))*pointIntegralIdeal W P := by
  classical
  let R := W.CoordinateRing
  let J : Ideal R := ∏ i,pointIntegralIdeal W (a i)
  let q := Ideal.Quotient.mkₐ K D
  let π := Ideal.Quotient.factorₐ K hle
  let f := π.toLinearMap
  haveI := Module.finite_of_finrank_eq_succ hlen
  have dj : Module.finrank K (R ⧸ J) = m := by
    rw [(quotientProductEquiv W a ai az).toLinearEquiv.finrank_eq]
    simp
  have hs : Function.Surjective f := Ideal.Quotient.factor_surjective hle
  have dk : Module.finrank K (LinearMap.ker f)=1 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
    change Module.finrank K (R ⧸ J) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K (R ⧸ D) at h
    rw [dj,show Module.finrank K (R ⧸ D)=m+1 from hlen] at h
    exact Nat.add_left_cancel h
  have jmem (x:R) : q x ∈ LinearMap.ker f ↔ x∈J := Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨t,tn⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0<Module.finrank K (LinearMap.ker f) by omega)
  obtain ⟨w,ew⟩ := Ideal.Quotient.mk_surjective (t : R ⧸ D)
  have ewt : q w=t := ew
  have jw : w∈J := (jmem w).mp (ewt ▸ t.2)
  have wz : q w ≠ 0 := fun h => tn (Subtype.ext (ewt.symm.trans h))
  have scalar (x:R) (hx:x∈J) : ∃ c:K, q x=c • q w := by
    let s : LinearMap.ker f := ⟨q x,(jmem x).mpr hx⟩
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' t tn).mp dk s
    refine ⟨c,?_⟩
    rw [ewt]
    exact (congrArg Subtype.val hc).symm
  let C : Ideal R := D.colon {w}
  have memC (r:R) : r∈C ↔ q r*q w=0 := by
    change r∈D.colon {w} ↔ _
    rw [Submodule.mem_colon_singleton,smul_eq_mul,←map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have proper : C≠⊤ := by
    intro h
    have z := (memC 1).mp (h ▸ Submodule.mem_top)
    exact wz (by simpa using z)
  haveI : Nontrivial (R ⧸ C) := Ideal.Quotient.nontrivial_iff.mpr proper
  have cdim : Module.finrank K (R ⧸ C)=1 := by
    apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    refine ⟨(algebraMap K (R ⧸ C)).injective,?_⟩
    intro v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨c,hc⟩ := scalar (x*w) (J.mul_mem_left _ jw)
    refine ⟨c,?_⟩
    change Ideal.Quotient.mk C (algebraMap K R c)=Ideal.Quotient.mk C x
    apply Ideal.Quotient.eq.mpr
    apply (memC _).mpr
    rw [map_sub,sub_mul,q.commutes,←Algebra.smul_def,←map_mul,hc,sub_self]
  obtain ⟨P,pz,eC⟩ := colength_one_point W C cdim
  let I := pointIntegralIdeal W P * J
  have inc : I ≤ D := by
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨c,hc⟩ := scalar y hy
    have z := (memC x).mp (eC ▸ hx)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (x*y)=0
    rw [map_mul,hc,mul_smul_comm,z,smul_zero]
  obtain ⟨fin,len⟩ := PointJets.augmented_ideal_power_length W a ai az P 1
  rw [pow_one] at fin len
  rw [if_neg pz,mul_one] at len
  haveI : Module.Finite K (R ⧸ I) := fin
  let g := (Ideal.Quotient.factorₐ K inc).toLinearMap
  have gs : Function.Surjective g := Ideal.Quotient.factor_surjective inc
  have gi : Function.Injective g := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (len.trans hlen.symm)).mpr gs
  refine ⟨P,pz,?_⟩
  rw [mul_comm]
  change D=I
  apply le_antisymm _ inc
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply gi
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

end OrbitSeven
