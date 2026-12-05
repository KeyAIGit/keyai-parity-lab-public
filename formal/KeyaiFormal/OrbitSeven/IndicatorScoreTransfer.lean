import KeyaiFormal.ProofsWT
import KeyaiFormal.OrbitSeven.CubicOrbitAgreement

noncomputable section
namespace OrbitSeven.SignedObservation
open Finset KeyaiFormal CubicOrbitAgreement

/-- Every Boolean relabelling of the same membership observation is included.
The full-domain score generously awards a correct answer at zero. -/
def IndicatorScoreTransfer : Prop :=
  ∀ {n : ℕ} [NeZero n], 1<n → Odd n → ∀ (M : ZMod n → Bool) (D : ℝ),
    ‖∑ k ∈ univ.erase (0 : ZMod n), (if M k then (1:ℂ) else 0)*sigmaC k‖ ≤ D →
    ∀ d : Bool → Bool,
    let h := (hits (d ∘ M) : ℝ)
    h / ((n:ℝ)-1) - 1/2 ≤ D/((n:ℝ)-1) ∧
    (h+1)/(n:ℝ) - ((n:ℝ)+1)/(2*(n:ℝ)) ≤ D/(n:ℝ)

theorem indicator_score_transfer : IndicatorScoreTransfer := by
  intro n _ hn odd M D bound d
  let t := univ.erase (0 : ZMod n)
  let T : ℝ := ∑ k ∈ t, (if M k then (1:ℝ) else 0)*(sgn k:ℝ)
  let δ := (signOf (d true) : ℝ)-(signOf (d false) : ℝ)
  have sc (k : ZMod n) : sigmaC k = (sgn k : ℂ) := by simp [sigmaC,sgn]
  have zero : (∑ k ∈ t, (sgn k : ℝ))=0 := by
    have he := ProofsWT.sum_sigma_erase odd
    simp only [sc] at he
    exact_mod_cast he
  have norm : |T| ≤ D := by
    have he : (∑ k ∈ t, (if M k then (1:ℂ) else 0)*sigmaC k)=(T:ℂ) := by
      simp only [T,Complex.ofReal_sum,Complex.ofReal_mul,sc]
      apply sum_congr rfl
      intro k _
      cases M k <;> simp
    change ‖∑ k ∈ t, (if M k then (1:ℂ) else 0)*sigmaC k‖ ≤ D at bound
    rwa [he,Complex.norm_real,Real.norm_eq_abs] at bound
  have per (k : ZMod n) : 2*(if signOf (d (M k))=sgn k then (1:ℝ) else 0) =
      1 + (signOf (d false):ℝ)*(sgn k:ℝ)+δ*((if M k then (1:ℝ) else 0)*(sgn k:ℝ)) := by
    cases M k <;> rcases ProofsF2.sgn_cases k with s|s <;>
      cases e : d true <;> cases f : d false <;> norm_num [δ,signOf,e,f,s]
  have sum := Finset.sum_congr (s₁:=t) rfl (fun k _ => per k)
  simp only [←Finset.mul_sum,Finset.sum_boole] at sum
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,zero,mul_zero,add_zero] at sum
  have ht : (t.card:ℝ)=(n:ℝ)-1 := by
    simp [t,card_erase_of_mem (mem_univ _),Nat.cast_sub (show 1≤n by omega)]
  change 2*(hits (d ∘ M):ℝ)=(∑ _ ∈ t, (1:ℝ)) + δ*T at sum
  have eqn : 2*(hits (d∘M):ℝ)=(n:ℝ)-1+δ*T := by
    simpa only [sum_const,nsmul_eq_mul,mul_one,ht] using sum
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have punct : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have score : 2*(hits (d∘M):ℝ) ≤ (n:ℝ)-1 + 2*D := by
    obtain ⟨neg,pos⟩ := abs_le.mp norm
    cases et : d true <;> cases ef : d false <;> simp [δ,signOf,et,ef] at eqn <;> linarith
  dsimp only
  constructor
  · rw [sub_le_iff_le_add]
    apply (div_le_iff₀ punct).mpr
    rw [add_mul,div_mul_cancel₀ _ punct.ne']
    linarith
  · rw [sub_le_iff_le_add]
    apply (div_le_iff₀ npos).mpr
    rw [add_mul,div_mul_cancel₀ _ npos.ne']
    have half : (((n:ℝ)+1)/(2*(n:ℝ)))*(n:ℝ)=((n:ℝ)+1)/2 := by field_simp
    rw [half]
    linarith

end OrbitSeven.SignedObservation
