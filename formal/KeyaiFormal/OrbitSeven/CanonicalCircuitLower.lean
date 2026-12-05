import KeyaiFormal.OrbitSeven.CanonicalExactLower
import KeyaiFormal.OrbitSeven.FreePoleUpper

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped Polynomial.Bivariate
namespace OrbitSeven.RationalCircuit
open FreePole InfinityFibre
variable {K : Type*} [Field K] (W : Affine K)

abbrev normDegree (a : W.CoordinateRing) := (Algebra.norm K[X] a).natDegree

/-- Both parts of one presentation of the function have bounded norm degree.
The denominator must be a nonzero element of the coordinate ring. -/
def Presented (F : W.FunctionField) (d : ℕ) : Prop :=
  ∃ a b : W.CoordinateRing, b≠0 ∧ algebraMap _ _ a / algebraMap W.CoordinateRing W.FunctionField b = F
    ∧ normDegree W a ≤ d ∧ normDegree W b ≤ d

/-- An arithmetic expression of depth *at most* t in the two affine coordinates.
Elements of K are free constants. A division gate requires a nonzero element
of K(E). Intermediate poles are permitted; the output labels use local residues. -/
inductive AtDepth : ℕ → W.FunctionField → Prop where
  | scalar (c : K) : AtDepth 0 (algebraMap K _ c)
  | x : AtDepth 0 (affineX W)
  | y : AtDepth 0 (affineY W)
  | lift {d F} : AtDepth d F → AtDepth (d+1) F
  | add {d F H} : AtDepth d F → AtDepth d H → AtDepth (d+1) (F+H)
  | sub {d F H} : AtDepth d F → AtDepth d H → AtDepth (d+1) (F-H)
  | mul {d F H} : AtDepth d F → AtDepth d H → AtDepth (d+1) (F*H)
  | div {d F H} : AtDepth d F → AtDepth d H → H≠0 → AtDepth (d+1) (F/H)

private theorem mult_bound (u v : W.CoordinateRing) {d e : ℕ}
    (a : normDegree W u≤d) (b : normDegree W v≤e) : normDegree W (u*v)≤d+e := by
  unfold normDegree at *
  rw [map_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add a b)

private theorem sum_bound (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h2 : (2:K)≠0)
    (u v : W.CoordinateRing) (d : ℕ) (hu : normDegree W u≤d) (hv : normDegree W v≤d) :
    normDegree W (u+v)≤d := by
  have hb (s : W.CoordinateRing) (hs : normDegree W s≤d) :=
    (pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2 s d).mpr (natDegree_le_iff_degree_le.mp hs)
  exact natDegree_le_iff_degree_le.mpr ((pole_iff_norm_degree_of_two_ne_zero W h₁ h₂ h₃ h2 _ d).mp
    (add_bounds W h₁ h₂ h₃ d (hb u hu) (hb v hv)))

private theorem leaf (a : W.CoordinateRing) (h : normDegree W a≤3) :
    Presented W (algebraMap _ W.FunctionField a) 3 :=
  ⟨a,1,one_ne_zero,by rw [map_one,div_one],h,by simp [normDegree]⟩

private theorem base_bound (p q : K[X]) (hp : p.degree ≤ 1) (hq : q.degree ≤ 0) :
    normDegree W (p • (1:W.CoordinateRing)+q • CoordinateRing.mk W Y) ≤ 3 := by
  apply natDegree_le_iff_degree_le.mpr
  rw [CoordinateRing.degree_norm_smul_basis,max_le_iff]
  exact ⟨(nsmul_le_nsmul_right hp 2).trans (by decide),
    (add_le_add_left (nsmul_le_nsmul_right hq 2) 3).trans (by decide)⟩

private theorem baseX : Presented W (affineX W) 3 := by
  apply leaf
  simpa only [zero_smul,add_zero,CoordinateRing.smul,mul_one] using
    base_bound W X 0 (by simp) (by simp)

private theorem baseY : Presented W (affineY W) 3 := by
  apply leaf
  simpa only [zero_smul,zero_add,one_smul] using
    base_bound W 0 1 (by simp) (by simp)

private theorem baseK (c : K) : Presented W (algebraMap K W.FunctionField c) 3 := by
  rw [IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]
  apply leaf
  change normDegree W (CoordinateRing.mk W (C (C c))) ≤ 3
  simpa only [zero_smul,add_zero,CoordinateRing.smul,mul_one] using
    base_bound W (C c) 0 (degree_C_le.trans (by decide)) (by simp)

theorem presentation_of_depth (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h2 : (2:K)≠0)
    {t : ℕ} {F : W.FunctionField} (h : AtDepth W t F) : Presented W F (3*2^t) := by
  let φ := algebraMap W.CoordinateRing W.FunctionField
  have nz {b : W.CoordinateRing} (h : b≠0) : φ b≠0 :=
    fun e => h (IsFractionRing.injective W.CoordinateRing W.FunctionField (e.trans (map_zero φ).symm))
  induction h with
  | scalar c => simpa using baseK W c
  | x => simpa using baseX W
  | y => simpa using baseY W
  | lift _ ih =>
    obtain ⟨a,b,bn,e,da,db⟩ := ih
    exact ⟨a,b,bn,e,da.trans (by rw [pow_succ]; omega),db.trans (by rw [pow_succ]; omega)⟩
  | add _ _ ih jh | sub _ _ ih jh | mul _ _ ih jh | div _ _ _ ih jh =>
    obtain ⟨a,b,bn,rfl,da,db⟩ := ih
    obtain ⟨c,d,dn,rfl,dc,dd⟩ := jh
    rw [pow_succ,←Nat.mul_assoc,Nat.mul_two]
    first
    | refine ⟨a*d+c*b,b*d,mul_ne_zero bn dn,?_,?_,mult_bound W _ _ db dd⟩
      · simp only [map_add,map_mul]
        field_simp [nz bn,nz dn,φ] <;> ring
      · exact sum_bound W h₁ h₂ h₃ h2 _ _ _ (mult_bound W _ _ da dd) (mult_bound W _ _ dc db)
    | refine ⟨a*d-c*b,b*d,mul_ne_zero bn dn,?_,?_,mult_bound W _ _ db dd⟩
      · simp only [map_sub,map_mul]
        field_simp [nz bn,nz dn,φ] <;> ring
      · rw [sub_eq_add_neg]
        apply sum_bound W h₁ h₂ h₃ h2 _ _ _ (mult_bound W _ _ da dd)
        simpa only [normDegree,norm_degree_neg] using mult_bound W _ _ dc db
    | exact ⟨a*c,b*d,mul_ne_zero bn dn,by simp only [map_mul]; rw [div_mul_div_comm],
        mult_bound W _ _ da dc,mult_bound W _ _ db dd⟩
    | have cn : c≠0 := by rintro rfl; simp_all
      exact ⟨a*d,b*c,mul_ne_zero bn cn,by simp only [map_mul]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring,
        mult_bound W _ _ da dd,mult_bound W _ _ db dc⟩

/-- A depth bound for exact rational-coordinate expressions. The hypothesis
requires the actual canonical label at every subgroup point, including O. -/
theorem canonical_depth_lower [DecidableEq K] (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (h2 : (2:K)≠0) (G : W.Point) (m : ℕ) (hm : 0<m) (order : addOrderOf G=2*m+1)
    (F : W.FunctionField) {t : ℕ} (expr : AtDepth W t F)
    (labels : CanonicalSigns W h₁ h₂ h₃ G m F) : m+1 ≤ 3*2^t := by
  obtain ⟨a,b,bn,repr,_,bd⟩ := presentation_of_depth W h₁ h₂ h₃ h2 expr
  have l := length_denominator_add_base W a b bn
  rw [repr] at l
  have low := canonical_exact_lower W h₁ h₂ h₃ h2 G m hm order F labels
  dsimp only [affineLength] at low
  dsimp only [normDegree] at bd
  omega

end OrbitSeven.RationalCircuit
