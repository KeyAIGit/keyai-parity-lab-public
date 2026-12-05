import KeyaiFormal.OrbitSeven.CanonicalBitEncoding

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven.StandardOrder
open InfinityFibre RationalCircuit

/-- Order of the standard generator, SEC 2 v2.0, §2.4.1. -/
def n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def m : ℕ := (n-1)/2

theorem parameters : 0<m ∧ n=2*m+1 ∧ m%2=0 := by decide

theorem depth_arithmetic {t : ℕ} (h : m+1≤3*2^t) : 254≤t := by
  by_contra! small
  have p : (2:ℕ)^t ≤ 2^253 := Nat.pow_le_pow_right (by decide) (by omega)
  have gap : 3*2^253 < m+1 := by decide
  omega

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h2 : (2:K)≠0)
include h2

/-- Numerical specialization assumes the supplied point has the published order.
It makes no assertion about a particular point's coordinates. -/
theorem exact_degree (G : W.Point) (ord : addOrderOf G=n) (F : W.FunctionField)
    (labels : CanonicalSigns W h₁ h₂ h₃ G m F) :
    ((m+2:ℕ):Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField :=
  canonical_even_rank_lower W h₁ h₂ h₃ h2 G m parameters.1
    (ord.trans parameters.2.1) parameters.2.2 F labels

theorem exact_bit_depth (G : W.Point) (ord : addOrderOf G=n) (B : W.FunctionField)
    {t : ℕ} (expr : AtDepth W t B) (labels : BitValues W h₁ h₂ h₃ G m B) : 254≤t := by
  have bound := bit_depth_lower W h₁ h₂ h₃ h2 G m parameters.1
    (ord.trans parameters.2.1) expr labels
  rw [if_pos parameters.2.2] at bound
  exact depth_arithmetic ((Nat.le_succ _).trans bound)

omit [W.IsElliptic] in
theorem exact_sign_depth (G : W.Point) (ord : addOrderOf G=n) (F : W.FunctionField)
    {t : ℕ} (expr : AtDepth W t F) (labels : CanonicalSigns W h₁ h₂ h₃ G m F) : 254≤t :=
  depth_arithmetic (canonical_depth_lower W h₁ h₂ h₃ h2 G m parameters.1
    (ord.trans parameters.2.1) F expr labels)

end OrbitSeven.StandardOrder
