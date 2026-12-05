import KeyaiFormal.OrbitSeven.RectangleFourierTransfer

noncomputable section
open KeyaiFormal Finset
namespace OrbitSeven

/-- Fourier upper bound for an arbitrary complex readout specified by a
finite character expansion. Taking the readout to be a set indicator gives
a Boolean readout. The mixed-moment bound is required only on nonzero
frequency pairs actually present in the expansion. Constant terms cancel.
The list may repeat a frequency, in which case its terms are counted
separately in the upper bound. -/
def BivariateFourierDiscrepancy : Prop :=
  ∀ {n p : ℕ} [NeZero n] [NeZero p], Odd n →
    ∀ (X Y : ZMod n → ZMod p) (F : ZMod p → ZMod p → ℂ) {m : ℕ}
      (u v : Fin m → ZMod p) (A : Fin m → ℂ),
    (∀ x y, F x y=∑ i, A i*ZMod.stdAddChar (u i*x+v i*y)) →
    ∀ (C : ℝ), 0≤C →
    (∀ i, u i≠0 ∨ v i≠0 → ∀ h : ZMod n, ‖RectangleTransfer.moment X Y (u i) (v i) h‖≤C) →
    ‖∑ k ∈ univ.erase (0:ZMod n), F (X k) (Y k)*sigmaC k‖ ≤
      C*(2+Real.log n) * ∑ i ∈ univ.filter (fun i => u i≠0 ∨ v i≠0), ‖A i‖

namespace BivariateTransfer

/-- Proof by one-dimensional inversion on the sign sequence, followed by
the triangle inequality in the supplied two-dimensional expansion. -/
theorem discrepancy : BivariateFourierDiscrepancy := by
  intro n p _ _ hn X Y F m u v A expand C nonneg mixed
  let S := univ.erase (0:ZMod n)
  let term (i : Fin m) := ∑ k∈S,ZMod.stdAddChar (u i*X k+v i*Y k)*sigmaC k
  let U := univ.filter (fun i => u i≠0 ∨ v i≠0)
  have sumEq :
      (∑ k∈S,F (X k) (Y k)*sigmaC k) = ∑ i∈U,A i*term i := by
    have e : (∑ k∈S,F (X k) (Y k)*sigmaC k) = ∑ i,A i*term i := by
      simp_rw [expand,Finset.sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp only [term,Finset.mul_sum,mul_assoc]
    rw [e]
    symm
    apply sum_subset (filter_subset _ _)
    intro i _ no
    have z : ¬(u i≠0 ∨ v i≠0) := fun h => no (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨e₁,e₂⟩ := not_or.mp z
    simp only [not_not] at e₁ e₂
    have balanced : (∑ k∈S,sigmaC k)=0 := ProofsWT.sum_sigma_erase hn
    simp only [term,e₁,e₂,zero_mul,add_zero,AddChar.map_zero_eq_one,one_mul,balanced,mul_zero]
  have bd (i : Fin m) (hi : i∈U) : ‖term i‖ ≤ C*(2+Real.log n) := by
    have hc := mixed i (mem_filter.mp hi).2
    have eq : term i=∑ j : ZMod n, ft sigmaC j * RectangleTransfer.moment X Y (u i) (v i) j := by
      unfold term RectangleTransfer.moment
      rw [show S=univ.erase (0:ZMod n) from rfl]
      simp only [Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [ProofsC44.inversion sigmaC k,Finset.mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [eq]
    calc
      _ ≤ ∑ j : ZMod n, ‖ft sigmaC j‖*C := (norm_sum_le _ _).trans
        (sum_le_sum (fun j _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)))
      _ = (∑ j : ZMod n,‖ft sigmaC j‖)*C := (sum_mul ..).symm
      _ ≤ C*(2+Real.log n) := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right (ProofsWT.sum_ft_sigma_le hn) nonneg
  change ‖∑ k∈S,F (X k) (Y k)*sigmaC k‖ ≤ C*(2+Real.log n)*∑ i∈U,‖A i‖
  rw [sumEq,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,mul_comm (C*(2+Real.log n))]
  exact mul_le_mul_of_nonneg_left (bd i hi) (norm_nonneg _)

end BivariateTransfer
end OrbitSeven
