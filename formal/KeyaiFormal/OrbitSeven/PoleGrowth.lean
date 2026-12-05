import KeyaiFormal.OrbitSeven.PoleDimension
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A Hilbert growth bound for the degree of a rational function on a short
Weierstrass curve. Multiplication by powers of a transcendental numerator /
denominator ratio produces independent bounded-pole sections. -/
noncomputable section
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped nonZeroDivisors
namespace OrbitSeven
namespace PoleGrowth

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

private theorem powers_independent (F : E) (ht : Transcendental K F) (k : ℕ) :
    LinearIndependent K (fun j : Fin (k+1) => F^(j:ℕ)) := by
  have hmono := ((basisMonomials K).linearIndependent.comp (fun j : Fin (k+1) => (j:ℕ)) Fin.val_injective)
  have hmap := hmono.map_injOn (aeval F).toLinearMap (transcendental_iff_injective.mp ht).injOn
  convert! hmap using 1
  funext j
  simp [Function.comp_def,← C_mul_X_pow_eq_monomial]

private theorem independent_grid {ι : Type*} [Fintype ι] (F : E) (ht : Transcendental K F)
    (v : ι → E) (hv : LinearIndependent (IntermediateField.adjoin K {F}) v) (k : ℕ) :
    LinearIndependent K (fun ij : ι × Fin (k+1) => v ij.1 * F^(ij.2:ℕ)) := by
  classical
  let L := IntermediateField.adjoin K {F}
  let F' : L := ⟨F,IntermediateField.mem_adjoin_simple_self K F⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let w (i : ι) : L := ∑ j : Fin (k+1), algebraMap K L (c (i,j)) * F'^(j:ℕ)
  have hw : ∑ i, w i • v i = 0 := by
    rw [← hc,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [w,Algebra.smul_def,map_sum,map_mul,map_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change (algebraMap L E ((algebraMap K L) (c (i,j))) * F^(j:ℕ)) * v i =
      (algebraMap K E) (c (i,j)) * (v i*F^(j:ℕ))
    rw [← IsScalarTower.algebraMap_apply]
    ring
  have hw' := Fintype.linearIndependent_iff.mp hv w hw
  intro ⟨i,j⟩
  have ev := congrArg (fun x : L => (x:E)) (hw' i)
  change (algebraMap L E) (w i) = 0 at ev
  simp only [w,map_sum,map_mul,map_pow,← IsScalarTower.algebraMap_apply] at ev
  have hF' : algebraMap L E F' = F := rfl
  rw [hF'] at ev
  exact Fintype.linearIndependent_iff.mp (powers_independent F ht k) (fun t => c (i,t))
    (by simpa only [Algebra.smul_def] using ev) j

private theorem mul_uniform {ι : Type*} [Fintype ι] (u : E) (hu : u≠0)
    {v : ι → E} (h : LinearIndependent K v) : LinearIndependent K (fun i => u*v i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  apply (mul_left_cancel₀ hu)
  rw [mul_zero,Finset.mul_sum,← hc]
  exact Finset.sum_congr rfl (fun i _ => by rw [Algebra.smul_def,Algebra.smul_def]; ring)

variable {K : Type*} [Field K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

include h₁ h₂ h₃ in
/-- The degree over the simple function field is bounded by the common pole
budget for numerator and denominator, without coprimality hypotheses. -/
theorem rank_ratio_le_of_two_ne_zero (h2 : (2:K)≠0) {u v : W.CoordinateRing} (hv : v≠0) (d : ℕ)
    (huD : (Algebra.norm K[X] u).natDegree ≤ d)
    (hvD : (Algebra.norm K[X] v).natDegree ≤ d)
    (ht : Transcendental K (algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v)) :
    Module.rank (IntermediateField.adjoin K {algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v})
      W.FunctionField ≤ (d:Cardinal) := by
  classical
  let φ := algebraMap W.CoordinateRing W.FunctionField
  let F := φ u / φ v
  let L := IntermediateField.adjoin K {F}
  have hvφ : φ v ≠ 0 := fun h => hv (IsFractionRing.injective _ W.FunctionField (h.trans (map_zero φ).symm))
  by_contra! H
  change (d:Cardinal) < Module.rank L W.FunctionField at H
  have hl : ((d+1:ℕ):Cardinal) ≤ Module.rank L W.FunctionField := by
    rw [Nat.cast_add_one,Cardinal.natCast_add_one_le_iff]; exact H
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_rank hl
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (W.CoordinateRing)⁰ f
  choose a ha using hb
  have hLI : LinearIndependent L (fun i => φ (a i)) := by
    have hbφ : φ b.val≠0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
    have he : (fun i => φ (a i)) = fun i => φ b.val * f i := by
      funext i
      exact (ha i).trans (Algebra.smul_def _ _)
    rw [he]
    exact mul_uniform _ hbφ hf
  let A (i : Fin (d+1)) := (Algebra.norm K[X] (a i)).natDegree
  let N := Finset.univ.sup A
  have aN (i) : A i ≤ N := Finset.le_sup (f:=A) (Finset.mem_univ i)
  let k := N+1
  let s (p : Fin (d+1) × Fin (k+1)) := a p.1 * u^(p.2:ℕ) * v^(k-p.2)
  have ind := independent_grid F ht (fun i => φ (a i)) hLI k
  have ind' := mul_uniform (φ v^k) (pow_ne_zero _ hvφ) ind
  have hs : LinearIndependent K s := by
    let ψ := (IsScalarTower.toAlgHom K W.CoordinateRing W.FunctionField).toLinearMap
    apply LinearIndependent.of_comp ψ
    convert! ind' using 1
    funext ij
    dsimp only [Function.comp_apply,ψ,s]
    change φ (a ij.1 * u^(ij.2:ℕ) * v^(k-ij.2)) = _
    simp only [map_mul,map_pow,F,div_pow]
    have q : ij.2.val+(k-ij.2.val)=k := by omega
    have pw : φ v^k = φ v^ij.2.val * φ v^(k-ij.2.val) := by rw [←pow_add,q]
    rw [pw]
    field_simp
  have hBound (p : Fin (d+1) × Fin (k+1)) :
      HasPoleAtMost W h₁ h₂ h₃ (s p) (N+k*d) := by
    rw [pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2]
    apply degree_le_natDegree.trans
    apply WithBot.coe_le_coe.mpr
    change (Algebra.norm K[X] (s p)).natDegree ≤ N+k*d
    dsimp only [s]
    rw [map_mul,map_mul,map_pow,map_pow]
    apply (natDegree_mul_le ..).trans
    apply (Nat.add_le_add (natDegree_mul_le ..) (natDegree_pow_le ..)).trans
    have h₀ := aN p.1
    dsimp only [A] at h₀
    have h₁' : ((Algebra.norm K[X] u)^p.2.val).natDegree ≤ p.2.val*(Algebra.norm K[X] u).natDegree := natDegree_pow_le
    have ha := Nat.mul_le_mul_left (p.2:ℕ) huD
    have hb' := Nat.mul_le_mul_left (k-p.2.val) hvD
    have q : p.2.val + (k-p.2.val) = k := by omega
    calc
      _ ≤ N + (p.2.val*d+(k-p.2.val)*d) := by omega
      _ = _ := by rw [← add_mul,q]
  have hcard := bounded_family_card_of_two_ne_zero W h₁ h₂ h₃ h2 (N+k*d) s hs hBound
  simp only [Fintype.card_prod,Fintype.card_fin] at hcard
  dsimp only [k] at hcard
  nlinarith

theorem rank_ratio_le {K : Type*} [Field K] [CharZero K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) {u v : W.CoordinateRing} (hv : v≠0) (d : ℕ)
    (huD : (Algebra.norm K[X] u).natDegree ≤ d)
    (hvD : (Algebra.norm K[X] v).natDegree ≤ d)
    (ht : Transcendental K (algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v)) :
    Module.rank (IntermediateField.adjoin K {algebraMap _ W.FunctionField u / algebraMap _ W.FunctionField v})
      W.FunctionField ≤ (d:Cardinal) :=
  rank_ratio_le_of_two_ne_zero W h₁ h₂ h₃ (by norm_num) hv d huD hvD ht

end PoleGrowth
end OrbitSeven
