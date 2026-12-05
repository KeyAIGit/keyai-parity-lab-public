import KeyaiFormal.OrbitSeven.StandardAgreementThreshold
import KeyaiFormal.OrbitSeven.FibreObservationBound
import KeyaiFormal.OrbitSeven.AdaptiveEqualityBound

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open InfinityFibre RationalCircuit
universe u v

def ExactSignPolarBound : Prop :=
  ∀ {K : Type u} [Field K] (W : Affine K) (h₁ : W.a₁=0) (h₂ : W.a₂=0)
    (h₃ : W.a₃=0) [DecidableEq K], (2:K)≠0 →
    ∀ (G : W.Point) (m : ℕ), 0<m → addOrderOf G=2*m+1 →
    ∀ F : W.FunctionField, CanonicalSigns W h₁ h₂ h₃ G m F → m+1 ≤ affineLength W F

def EvenExactSignFieldBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), (2:K)≠0 →
    ∀ (G : W.Point) (m : ℕ), 0<m → addOrderOf G=2*m+1 → m%2=0 →
    ∀ F : W.FunctionField, CanonicalSigns W h₁ h₂ h₃ G m F →
      ((m+2:ℕ):Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField

def SignAgreementBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [W.IsElliptic], (2:K)≠0 →
    ∀ (G : W.Point) {m : ℕ}, 0<m → addOrderOf G=2*m+1 →
    ∀ F : W.FunctionField, F≠1 → F≠ -1 → ∀ {d : ℕ},
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal) →
      CanonicalAgreement.full W h₁ h₂ h₃ G m F ≤ 2*d

def StandardSignDepthBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), (2:K)≠0 →
    ∀ G : W.Point, addOrderOf G=StandardOrder.n →
    ∀ (F : W.FunctionField) {t : ℕ}, AtDepth W t F →
      CanonicalSigns W h₁ h₂ h₃ G StandardOrder.m F → 254≤t

def ExactBitFieldBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [W.IsElliptic], (2:K)≠0 →
    ∀ (G : W.Point) (m : ℕ), 0<m → addOrderOf G=2*m+1 →
    ∀ B : W.FunctionField, BitValues W h₁ h₂ h₃ G m B →
      ((if m%2=0 then m+2 else m+1 : ℕ):Cardinal) ≤
        Module.rank (IntermediateField.adjoin K {B}) W.FunctionField

def StandardBitDepthBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), (2:K)≠0 →
    ∀ G : W.Point, addOrderOf G=StandardOrder.n →
    ∀ (B : W.FunctionField) {t : ℕ}, AtDepth W t B →
      BitValues W h₁ h₂ h₃ G StandardOrder.m B → 254≤t

def RawBitAgreementBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) [W.IsElliptic], (2:K)≠0 →
    ∀ (G : W.Point) {m : ℕ}, 0<m → addOrderOf G=2*m+1 →
    ∀ B : W.FunctionField, B≠0 → B≠1 → ∀ {t : ℕ}, AtDepth W t B →
      CanonicalAgreement.fullBits W h₁ h₂ h₃ G m B ≤ 6*2^t

def StandardBitMajorityDepthBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) [W.IsElliptic]
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0), (2:K)≠0 →
    ∀ G : W.Point, addOrderOf G=StandardOrder.n →
    ∀ (B : W.FunctionField) {t : ℕ}, AtDepth W t B →
      StandardOrder.m+1 < CanonicalAgreement.fullBits W h₁ h₂ h₃ G StandardOrder.m B → 253≤t

def EqualityFlagAgreementBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) {ι : Type v} [Fintype ι]
    (G : W.Point) (m : ℕ), 0 < m → addOrderOf G=2*m+1 →
    ∀ (H : ι → W.FunctionField) (r : ι → K) (d : ι → ℕ),
    (∀ i, (∀ c : K, H i ≠ algebraMap K W.FunctionField c) →
      Module.rank (IntermediateField.adjoin K {H i}) W.FunctionField ≤ (d i : Cardinal)) →
    ∀ flags : W.Point → ι → Bool,
    (∀ P, P ≠ 0 → ∀ i, flags P i = true ↔ FreePole.HasFiniteValue W (H i) (r i) P) →
    ∀ (read : (ι → Bool) → Bool) (atO : Bool),
    let a := FibreObservation.hits (fun j : Fin m => read (flags (PuncturedParity.evenPoint G j))) false
    let b := FibreObservation.hits (fun j : Fin m => read (flags (PuncturedParity.oddPoint G j))) true
    a+b ≤ m+∑ i, d i ∧ a+b+(if atO=false then 1 else 0) ≤ m+1+∑ i, d i

open FibreObservation in
def AdaptiveEqualityAgreementBound : Prop :=
  ∀ {K : Type u} [Field K] [DecidableEq K] (W : Affine K) {ι : Type v} [DecidableEq ι]
    (G : W.Point) (m : ℕ), 0<m → addOrderOf G=2*m+1 →
    ∀ (T : Questions ι) (H : ι → W.FunctionField) (r : ι → K) (d : ι → ℕ)
      (b : Bool) (s : Finset ι), Path (genericFlag W H r) T b s →
    (∀ i ∈ s, (∀ c : K, H i ≠ algebraMap K W.FunctionField c) →
      Module.rank (IntermediateField.adjoin K {H i}) W.FunctionField ≤ (d i : Cardinal)) →
    ∀ f : W.Point → ι → Bool,
    (∀ P, P ≠ 0 → ∀ i ∈ s, f P i = true ↔ FreePole.HasFiniteValue W (H i) (r i) P) →
    ∀ ans : W.Point → Bool, (∀ P, P ≠ 0 → ∃ t, Path (f P) T (ans P) t) →
    let a := hits (fun j : Fin m => ans (PuncturedParity.evenPoint G j)) false
    let b' := hits (fun j : Fin m => ans (PuncturedParity.oddPoint G j)) true
    a+b' ≤ m+∑ i ∈ s, d i ∧ a+b'+(if ans 0=false then 1 else 0) ≤ m+1+∑ i ∈ s, d i

end OrbitSeven
