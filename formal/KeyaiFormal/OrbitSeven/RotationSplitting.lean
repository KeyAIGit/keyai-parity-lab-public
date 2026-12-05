import KeyaiFormal.OrbitSeven.RotationTrace
import KeyaiFormal.OrbitSeven.CMEigenCount

/-! The two cubic-rotation kernels give coordinates on the complete seven-torsion
of a smooth short curve with vanishing linear coefficient. -/
open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven
namespace RotationSplitting

variable {A : Type*} [AddCommGroup A]
variable (ρ : A →+ A) (cubic : ∀ P : A, ρ (ρ (ρ P)) = P)
variable (trace : ∀ P : A, P + ρ P + ρ (ρ P) = 0)

include trace in
private theorem trace_sq (P : A) : ρ (ρ P) = -P - ρ P := by
  have h := eq_neg_of_add_eq_zero_right (trace P)
  calc
    ρ (ρ P) = -(P+ρ P) := h
    _ = _ := by abel

private theorem seven_of_double {σ : A →+ A} (hσ : ∀ P : A, σ (σ (σ P)) = P)
    {P : A} (h : σ P = 2 • P) : (7:ℕ) • P = 0 := by
  have h8 := hσ P
  simp only [h,map_nsmul,smul_smul] at h8
  calc
    (7:ℕ) • P = (8:ℕ) • P - P := by abel
    _ = 0 := by rw [show (8:ℕ) • P=P from h8,sub_self]

include cubic trace in
/-- Addition of a point from each of the two rotation kernels is a bijection
onto the full solution set of 7P=0. -/
def sevenEquiv :
    {P : A // ρ P = 2 • P} × {Q : A // ρ (ρ Q) = 2 • Q} ≃
    {T : A // (7:ℕ) • T = 0} := by
  let X (P : A) : A := 2 • P + 3 • ρ P
  let Y (P : A) : A := -P - 3 • ρ P
  have addXY (P : A) : X P + Y P = P := by dsimp [X,Y]; abel
  have s2 (P : A) : ρ (ρ P) = -P - ρ P := trace_sq ρ trace P
  have sqcube (P : A) : (ρ.comp ρ) ((ρ.comp ρ) ((ρ.comp ρ) P)) = P := by
    change ρ (ρ (ρ (ρ (ρ (ρ P)))))=P
    rw [cubic,cubic]
  have torsA {a : A} (ha : ρ a=2 • a) : (7:ℕ) • a=0 := seven_of_double cubic ha
  have torsB {b : A} (hb : ρ (ρ b)=2 • b) : (7:ℕ) • b=0 :=
    seven_of_double sqcube hb
  have fst_eq {P : A} (hp : (7:ℕ) • P = 0) : ρ (X P) = 2 • X P := by
    have hr : (7:ℕ) • ρ P = 0 := by rw [← map_nsmul, hp, map_zero]
    dsimp only [X]
    rw [map_add,map_nsmul,map_nsmul,s2]
    calc
      _ = 2 • (2 • P + 3 • ρ P) - 7 • P - 7 • ρ P := by abel
      _ = _ := by rw [hp,hr,sub_zero,sub_zero]
  have snd_eq {P : A} (hp : (7:ℕ) • P = 0) : ρ (ρ (Y P)) = 2 • Y P := by
    have hr : (7:ℕ) • ρ P = 0 := by rw [← map_nsmul, hp, map_zero]
    dsimp only [Y]
    simp only [map_sub,map_neg,map_nsmul,s2]
    calc
      _ = 2 • (-P - 3 • ρ P) + 7 • ρ P := by abel
      _ = _ := by rw [hr,add_zero]
  refine ⟨fun ab => ⟨ab.1.1+ab.2.1,by rw [nsmul_add,torsA ab.1.2,torsB ab.2.2,add_zero]⟩,
    fun T => (⟨X T.1,fst_eq T.2⟩, ⟨Y T.1,snd_eq T.2⟩),?_,?_⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have ha7 := torsA ha
    have hb7 := torsB hb
    have hrb : ρ b = -(3 • b) := by
      have he := trace b
      rw [hb] at he
      calc
        ρ b = b+ρ b+2 • b-3 • b := by abel
        _ = _ := by rw [he,zero_sub]
    apply Prod.ext <;> apply Subtype.ext
    · change 2 • (a+b) + 3 • ρ (a+b)=a
      rw [map_add,ha,hrb]
      calc
        _ = a+7 • a-7 • b := by abel
        _ = a := by rw [ha7,hb7,add_zero,sub_zero]
    · change -(a+b) - 3 • ρ (a+b)=b
      rw [map_add,ha,hrb]
      calc
        _ = b-7 • a+7 • b := by abel
        _ = b := by rw [ha7,hb7,sub_zero,add_zero]
  · intro T
    exact Subtype.ext (addXY T.1)

private theorem card_kernel (σ : A →+ A) (h : (doublingEigenpoints σ).ncard=6) :
    Nat.card {P : A // σ P = 2 • P} = 7 := by
  let E : Set A := {P | σ P = 2 • P}
  have he : E = insert 0 (doublingEigenpoints σ) := by
    ext P
    change (σ P = 2 • P) ↔ P=0 ∨ (P≠0 ∧ σ P=2 • P)
    by_cases hP : P=0 <;> simp [hP]
  change E.ncard=7
  rw [he, Set.ncard_insert_of_notMem (fun h₀ => h₀.1 rfl) (Set.finite_of_ncard_pos (h ▸ by decide)),h]

include cubic trace in
/-- The exact cardinality follows from the trace relation and the two
nonidentity eigenpoint counts, without a prior bound on the torsion set. -/
theorem ncard_seven (h₁ : (doublingEigenpoints ρ).ncard=6)
    (h₂ : (doublingEigenpoints (ρ.comp ρ)).ncard=6) :
    {P : A | (7:ℕ) • P=0}.ncard=49 := by
  change Nat.card {P : A // (7:ℕ) • P=0}=49
  rw [← Nat.card_congr (sevenEquiv ρ cubic trace),Nat.card_prod,card_kernel ρ h₁]
  change 7 * Nat.card {P : A // (ρ.comp ρ) P=2 • P}=49
  rw [card_kernel _ h₂]

end RotationSplitting

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K]
variable (W : Affine K) [W.IsElliptic]
variable (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0) (h₄ : W.a₄=0)

include h₁ h₂ h₃ h₄ in
/-- On every smooth short model y²=x³+b, the complete seven-torsion has
49 points. The proof uses the two factors of seven in the cubic endomorphism ring. -/
theorem ncard_seven_torsion_from_rotation (z : K) (hz : z^2+z+1=0) :
    {P : W.Point | (7:ℕ) • P=0}.ncard=49 := by
  have hz3 : z^3=1 := by linear_combination (z-1)*hz
  have hz1 : z≠1 := by rintro rfl; norm_num at hz
  have hz2 : (z^2)^2+z^2+1=0 := by linear_combination (z^2-z+1)*hz
  have hz23 : (z^2)^3=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,hz3,one_pow]
  let ρ := (cubeRotation W h₁ h₂ h₃ h₄ z hz3).toAddMonoidHom
  have sqeq : ρ.comp ρ = (cubeRotation W h₁ h₂ h₃ h₄ (z^2) hz23).toAddMonoidHom :=
    AddMonoidHom.ext (cubeRotation_square_apply W h₁ h₂ h₃ h₄ z hz3)
  apply RotationSplitting.ncard_seven ρ (cubeRotation_cube_apply W h₁ h₂ h₃ h₄ z hz3)
    (cubeRotation_trace W h₁ h₂ h₃ h₄ z hz3 hz1)
  · exact six_rotation_eigenpoints W h₁ h₂ h₃ h₄ z hz hz3
  · rw [sqeq]
    exact six_rotation_eigenpoints W h₁ h₂ h₃ h₄ (z^2) hz2 hz23

end OrbitSeven
