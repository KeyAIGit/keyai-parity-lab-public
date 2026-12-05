import KeyaiFormal.OrbitSeven.PoleDimension

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.PrescribedDivisors
variable {K : Type*} [Field K] (W : Affine K)

private def slots (m : ℕ) : (degreeLT K (m+1) × degreeLT K m) →ₗ[K] W.CoordinateRing where
  toFun v := (v.1.1 : K[X]) • (1 : W.CoordinateRing) + (v.2.1 : K[X]) • CoordinateRing.mk W Y
  map_add' := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [add_smul]; abel
  map_smul' := by rintro c ⟨_,_⟩; simp [smul_add,smul_assoc]

/-- A finite-colength ideal of colength at most 2m contains a nonzero
section of norm degree at most 2m+1. The witness space consists of m+1
powers of x and m powers of x multiplied by y. -/
theorem small_ideal_section (I : Ideal W.CoordinateRing) [Module.Finite K (W.CoordinateRing ⧸ I)]
    (m : ℕ) (h : Module.finrank K (W.CoordinateRing ⧸ I) ≤ 2*m) :
    ∃ b : W.CoordinateRing, b ∈ I ∧ b ≠ 0 ∧ (Algebra.norm K[X] b).natDegree ≤ 2*m+1 := by
  classical
  let g := ((Ideal.Quotient.mkₐ K I).toLinearMap).comp (slots W m)
  have hm (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
    rw [(degreeLTEquiv K n).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  haveI (n : ℕ) : Module.Finite K (degreeLT K n) := Module.Finite.equiv (degreeLTEquiv K n).symm
  have not_inj : ¬Function.Injective g := by
    intro hi
    have c := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_prod,hm,hm] at c
    omega
  rw [injective_iff_map_eq_zero g] at not_inj
  push Not at not_inj
  obtain ⟨⟨⟨p,hp⟩,⟨q,hq⟩⟩,k,nz⟩ := not_inj
  let b : W.CoordinateRing := p • 1 + q • CoordinateRing.mk W Y
  have bn : b ≠ 0 := by
    intro e
    obtain ⟨p0,q0⟩ := CoordinateRing.smul_basis_eq_zero e
    apply nz
    exact Prod.ext (Subtype.ext p0) (Subtype.ext q0)
  refine ⟨b,Ideal.Quotient.eq_zero_iff_mem.mp k,bn,?_⟩
  letI := Module.Free.of_basis (CoordinateRing.basis W)
  letI := Module.Finite.of_basis (CoordinateRing.basis W)
  have N := CoordinateRing.degree_norm_smul_basis (W':=W) p q
  change (Algebra.norm K[X] b).degree = _ at N
  rw [degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr bn)] at N
  apply (WithBot.coe_le_coe (α:=ℕ)).mp
  change (((Algebra.norm K[X] b).natDegree : ℕ) : WithBot ℕ) ≤ ((2*m+1:ℕ):WithBot ℕ)
  rw [N]
  apply max_le
  · by_cases e : p=0
    · simp [e]
    rw [mem_degreeLT,degree_eq_natDegree e] at hp
    rw [degree_eq_natDegree e,two_nsmul]
    norm_cast at hp ⊢
    omega
  · by_cases e : q=0
    · simp [e]
    rw [mem_degreeLT,degree_eq_natDegree e] at hq
    rw [degree_eq_natDegree e,two_nsmul]
    norm_cast at hq ⊢
    omega

end OrbitSeven.PrescribedDivisors
