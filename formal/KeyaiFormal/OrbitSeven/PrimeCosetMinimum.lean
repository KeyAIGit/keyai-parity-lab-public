import KeyaiFormal.OrbitSeven.FibreCardinality
import KeyaiFormal.OrbitSeven.CosetMobius
import KeyaiFormal.OrbitSeven.PoleGrowth
import Mathlib.Algebra.CharZero.Infinite

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
open FreePole
variable {K : Type*} [Field K] [DecidableEq K] [hChar : CharZero K] (W : Affine K)
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)

def separatesCosets {q : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ) (c e : (ZMod q)ˣ)
    (P : W.Point) (F : W.FunctionField) : Prop :=
  (∀ Q ∈ Set.range (cosetPoint H c P), HasFiniteValue W F 1 Q) ∧
  (∀ Q ∈ Set.range (cosetPoint H e P), HasFiniteValue W F (-1) Q)

private theorem nonconstant {q : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ)
    (c e : (ZMod q)ˣ) (P : W.Point) (hp : addOrderOf P=q) {F : W.FunctionField}
    (hf : separatesCosets W H c e P F) : F ≠ algebraMap K W.FunctionField 1 := by
  intro he
  let Q := cosetPoint H e P 1
  have h := hf.2 Q ⟨1,rfl⟩
  have nz : Q ≠ 0 := cosetPoint_ne_zero H e P hp 1
  rw [he] at h
  cases eq : Q with
  | zero => exact nz eq
  | some x y p =>
    rw [eq] at h
    have bad := finite_value_unique W h (at_const W p (1:K))
    norm_num at bad

include hChar in
private theorem lower {q : ℕ} [Fact q.Prime] (H : Subgroup (ZMod q)ˣ) (hi : H.index=2)
    (c e : (ZMod q)ˣ) (P : W.Point) (hp : addOrderOf P=q) (F : W.FunctionField)
    (hf : separatesCosets W H c e P F) :
    (↑((q-1)/2) : Cardinal) ≤ Module.rank (IntermediateField.adjoin K {F}) W.FunctionField := by
  classical
  letI := Fintype.ofFinite H
  have card : Fintype.card H=(q-1)/2 := by
    have h := cosetPoint_ncard H hi c P hp
    rwa [Set.ncard_range_of_injective (cosetPoint_injective H c P hp),Nat.card_eq_fintype_card] at h
  let idx := (Fintype.equivFinOfCardEq card).symm
  exact fibre_card_le_rank W (fun i => cosetPoint H c P (idx i))
    ((cosetPoint_injective H c P hp).comp idx.injective)
    (fun i => cosetPoint_ne_zero H c P hp (idx i)) F 1
    (fun i => hf.1 _ ⟨idx i,rfl⟩) (nonconstant W H c e P hp hf)

include h₁ h₂ h₃ in
/-- Exact map degree for two distinct multiplicative index-two cosets on a
    marked subgroup of any prime order at least five. The zero point is
    outside the prescriptions. Poles may lie anywhere away from the inputs. -/
theorem prime_coset_minimum {q : ℕ} [Fact q.Prime] (hq : 5 ≤ q)
    (H : Subgroup (ZMod q)ˣ) (hi : H.index=2) (c e : (ZMod q)ˣ)
    (hd : c⁻¹*e ∉ H) (P : W.Point) (hp : addOrderOf P=q) (d : ℕ) :
    (∃ F : W.FunctionField, separatesCosets W H c e P F ∧
      Module.rank (IntermediateField.adjoin K {F}) W.FunctionField ≤ (d:Cardinal)) ↔
      (q-1)/2 ≤ d := by
  constructor
  · rintro ⟨F,hf,hd'⟩
    exact_mod_cast (lower W H hi c e P hp F hf).trans hd'
  · intro hm
    obtain ⟨F,⟨u,v,hv,_,huD,hvD,hrep⟩,_,ha,hb⟩ :=
      exists_free_coset_separator_with_fraction W h₁ h₂ h₃ hq H hi c e hd P hp
    have hf : separatesCosets W H c e P F := ⟨ha,hb⟩
    have ht := FreeFibreLower.transcendental_of_value W F 1 (cosetPoint H c P 1)
      (ha _ ⟨1,rfl⟩) (nonconstant W H c e P hp hf)
    refine ⟨F,hf,?_⟩
    rw [hrep] at ht ⊢
    exact (PoleGrowth.rank_ratio_le W h₁ h₂ h₃ hv _ huD hvD.le ht).trans (by exact_mod_cast hm)

end OrbitSeven
