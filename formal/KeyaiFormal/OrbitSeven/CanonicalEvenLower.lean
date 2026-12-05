import KeyaiFormal.OrbitSeven.CanonicalSaturation
import KeyaiFormal.OrbitSeven.ResidualGroupSums
import KeyaiFormal.OrbitSeven.ResidualCancellation
import KeyaiFormal.OrbitSeven.SmoothAffineNormality
import KeyaiFormal.OrbitSeven.NormalPolarBound

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.InfinityFibre
open FreePole PuncturedParity
variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

/-- For even m, a rational function with the exact canonical sign at all 2m+1
points (including the true residue at the origin) has at least m+2 affine poles,
counted with multiplicity. Both K and its group of rational points may be finite. -/
theorem canonical_even_polar_lower (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) (heven : m%2=0)
    (F : W.FunctionField) (vs : CanonicalSigns W h₁ h₂ h₃ G m F) : m+2 ≤ affineLength W F := by
  have bound := canonical_exact_lower W h₁ h₂ h₃ h2 G m hm ord F vs
  by_contra! bad
  have len : affineLength W F=m+1 := by omega
  obtain ⟨ea,eb,n⟩ := exact_sign_saturation W h₁ h₂ h₃ h2 G m hm ord F vs len
  obtain ⟨_,bi,_,bz,_,_⟩ := punctured_families G ord hm
  obtain ⟨T,_,eT⟩ := relative_length_one_point W (oddPoint G) bi bz _ eb n
  have vals (i : Fin m) : HasFiniteValue W F 1 (evenPoint G i) := by
    have v := vs.2 ⟨2*i.val+1,by omega⟩
    change HasFiniteValue W F (if Even (2*i.val+1+1) then 1 else -1) _ at v
    rw [if_pos (show Even (2*i.val+1+1) from ⟨i.val+1,by omega⟩)] at v
    exact v
  have minus := vs.2 (⟨0,by omega⟩:Fin (2*m))
  change HasFiniteValue W F (if Even (1:ℕ) then 1 else -1) (1 • G) at minus
  rw [if_neg (by decide : ¬Even (1:ℕ)),one_nsmul] at minus
  have avoids (Q : W.Point) (c d : K) (v : HasFiniteValue W F c Q) (ne : c≠d) :
      F≠algebraMap K W.FunctionField d := by
    intro h
    rw [h] at v
    cases Q with
    | zero => exact v.elim
    | some x y h => exact ne (finite_value_unique W v (at_const W h d))
  have hp : F≠1 := by
    rw [← map_one (algebraMap K W.FunctionField)]
    exact avoids _ _ _ minus (by intro h; exact h2 (by linear_combination -h))
  have hn : -F≠1 := by
    intro e
    have h := avoids _ _ (-1) (vals ⟨0,hm⟩) (by intro h; exact h2 (by linear_combination h))
    exact h (by rw [map_neg,map_one]; exact neg_eq_iff_eq_neg.mp e)
  exact PrescribedDivisors.no_even_residual_ideals W h2 m hm heven G T F hp hn vals ea
    (eT.trans (mul_comm _ _))

/-- The same improved lower bound applies to the field-extension degree,
without an integrally-closed-ring premise external to the given smooth model. -/
theorem canonical_even_rank_lower (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m)
    (ord : addOrderOf G=2*m+1) (heven : m%2=0)
    (F : W.FunctionField) (vs : CanonicalSigns W h₁ h₂ h₃ G m F) :
    ((m+2:ℕ):Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField := by
  letI := QuadraticNormality.smooth_affine_normal_of_two_ne_zero W h2 h₁ h₂ h₃
  have h := canonical_even_polar_lower W h₁ h₂ h₃ h2 G m hm ord heven F vs
  exact (Nat.cast_le.mpr h).trans (PrescribedDivisors.affine_length_le_rank_of_normal W F)

end OrbitSeven.InfinityFibre
