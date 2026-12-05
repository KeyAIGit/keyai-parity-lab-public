import KeyaiFormal.OrbitSeven.WeightedPole
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Polynomial.Bivariate
namespace OrbitSeven
variable {K ι : Type*} [Field K] [Fintype ι] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

private def basisSlot (d : ℕ) (f : W.CoordinateRing) :
    (degreeLT K (d/2+1) × degreeLT K ((d+1)/2)) →ₗ[K] W.CoordinateRing where
  toFun v := (v.1.1 : K[X]) • (1 : W.CoordinateRing) + (v.2.1 : K[X]) • f
  map_add' := by rintro ⟨p,q⟩ ⟨r,s⟩; simp [add_smul]; abel
  map_smul' := by rintro c ⟨p,q⟩; simp [smul_add,smul_assoc]

/-- A uniform linear upper bound on the number of independent affine sections
    with poles bounded by d at O. -/
theorem bounded_family_card_of_two_ne_zero (h2 : (2:K) ≠ 0) (d : ℕ) (s : ι → W.CoordinateRing)
    (hs : LinearIndependent K s) (hb : ∀ i, HasPoleAtMost W h₁ h₂ h₃ (s i) d) :
    Fintype.card ι ≤ d+1 := by
  classical
  choose p q repr using fun i => CoordinateRing.exists_smul_basis_eq (s i)
  have bounds (i) := (pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2 _ d).mp (hb i)
  have degs (i) := bounds i
  replace degs : ∀ i, (2 • (p i).degree ≤ (d:WithBot ℕ)) ∧
      (2 • (q i).degree + 3 ≤ (d:WithBot ℕ)) := by
    intro i
    have bd := bounds i
    rw [←repr i,CoordinateRing.degree_norm_smul_basis] at bd
    exact max_le_iff.mp bd
  have hp (i) : p i ∈ degreeLT K (d/2+1) := by
    by_cases h : p i=0
    · simp [h]
    rw [mem_degreeLT,degree_eq_natDegree h]
    have u := (degs i).1
    rw [degree_eq_natDegree h,two_nsmul] at u
    norm_cast at u ⊢
    omega
  have hq (i) : q i ∈ degreeLT K ((d+1)/2) := by
    by_cases h : q i=0
    · simp [h]
    rw [mem_degreeLT,degree_eq_natDegree h]
    have u := (degs i).2
    rw [degree_eq_natDegree h,two_nsmul] at u
    norm_cast at u ⊢
    omega
  let v (i : ι) : degreeLT K (d/2+1) × degreeLT K ((d+1)/2) :=
    (⟨p i,hp i⟩,⟨q i,hq i⟩)
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (basisSlot W d (CoordinateRing.mk W Y))
    convert! hs using 1
    exact funext repr
  have hcard (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
    rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  haveI (n : ℕ) : Module.Finite K (degreeLT K n) := Module.Finite.equiv (degreeLTEquiv K n).symm
  have card := hv.fintype_card_le_finrank
  rw [Module.finrank_prod,hcard,hcard] at card
  omega

theorem bounded_family_card {K ι : Type*} [Field K] [CharZero K] [Fintype ι] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (d : ℕ) (s : ι → W.CoordinateRing)
    (hs : LinearIndependent K s) (hb : ∀ i, HasPoleAtMost W h₁ h₂ h₃ (s i) d) :
    Fintype.card ι ≤ d+1 :=
  bounded_family_card_of_two_ne_zero W h₁ h₂ h₃ (by norm_num) d s hs hb

end OrbitSeven
