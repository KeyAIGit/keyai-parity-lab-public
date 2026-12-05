import KeyaiFormal.ProofsWT

noncomputable section
namespace OrbitSeven.RectangleTransfer
open Finset KeyaiFormal

local notation "ec" => ZMod.stdAddChar
variable {n p : ℕ} [NeZero n] [NeZero p]

/-- Mixed Fourier moment, always omitting the group identity. -/
def moment (X Y : ZMod n → ZMod p) (a b : ZMod p) (h : ZMod n) : ℂ :=
  ∑ k ∈ univ.erase (0 : ZMod n), ec (a*X k+b*Y k) * ec (h*k)

private theorem signedMoment (hn : Odd n) (X Y : ZMod n → ZMod p) (a b : ZMod p)
    {C : ℝ} (hc : 0 ≤ C)
    (h : a≠0 ∨ b≠0 → ∀ j, ‖moment X Y a b j‖ ≤ C) :
    ‖∑ k ∈ univ.erase (0 : ZMod n), ec (a*X k+b*Y k) * sigmaC k‖ ≤
      C * (2 + Real.log n) := by
  by_cases hz : a=0 ∧ b=0
  · obtain ⟨rfl,rfl⟩ := hz
    simpa [ProofsWT.sum_sigma_erase hn] using
      (show 0 ≤ C*(2+Real.log n) by positivity)
  · have h' : a≠0 ∨ b≠0 := not_and_or.mp hz
    have expansion :
        (∑ k ∈ univ.erase (0 : ZMod n), ec (a*X k+b*Y k)*sigmaC k) =
        ∑ j : ZMod n, ft sigmaC j * moment X Y a b j := by
      simp only [moment, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ProofsC44.inversion sigmaC k, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [expansion]
    calc
      _ ≤ ∑ j : ZMod n, ‖ft sigmaC j‖*C :=
        (norm_sum_le _ _).trans (sum_le_sum (fun j _ => by rw [norm_mul]; gcongr; exact h h' j))
      _ = (∑ j : ZMod n, ‖ft sigmaC j‖)*C := by rw [sum_mul]
      _ ≤ _ := by rw [mul_comm C]; gcongr; exact ProofsWT.sum_ft_sigma_le hn

/-- The group-character estimate is an explicit hypothesis. The zero
frequency pair cancels because the nonzero canonical labels are balanced. -/
theorem rectangle_transfer (hn : Odd n) (X Y : ZMod n → ZMod p)
    (u v : ZMod p → ℂ) (C : ℝ) (hc : 0≤C)
    (h : ∀ a b : ZMod p, a≠0 ∨ b≠0 → ∀ j, ‖moment X Y a b j‖ ≤ C) :
    ‖∑ k ∈ univ.erase (0 : ZMod n), (u (X k)*v (Y k))*sigmaC k‖ ≤
      ((∑ a : ZMod p, ‖ft u a‖)*(∑ b : ZMod p, ‖ft v b‖))*(C*(2+Real.log n)) := by
  let S := univ.erase (0 : ZMod n)
  let T (a b : ZMod p) := ∑ k ∈ S, ec (a*X k+b*Y k)*sigmaC k
  have expansion : (∑ k ∈ S, (u (X k)*v (Y k))*sigmaC k) =
      ∑ a : ZMod p, ∑ b : ZMod p, (ft u a*ft v b)*T a b := by
    simp only [T, Finset.mul_sum]
    conv_rhs => enter [2,a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ProofsC44.inversion u (X k),ProofsC44.inversion v (Y k)]
    simp only [Finset.sum_mul,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [AddChar.map_add_eq_mul]; ring))
  change ‖∑ k ∈ S, _‖ ≤ _
  rw [expansion]
  let L := C*(2+Real.log n)
  calc
    _ ≤ ∑ a : ZMod p, ∑ b : ZMod p, (‖ft u a‖*‖ft v b‖)*L := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro a _
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro b _
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_left (signedMoment hn X Y a b hc (h a b))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp only [L,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]

end OrbitSeven.RectangleTransfer
