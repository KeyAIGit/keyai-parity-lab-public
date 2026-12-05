import KeyaiFormal.OrbitSeven.OrderSevenMinimum

open WeierstrassCurve WeierstrassCurve.Affine
namespace OrbitSeven

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Algebra K L]

/-- Base change through a field extension acts on the optional affine ordinate
    by applying the given field embedding. -/
theorem ordinate_baseChange (W : Affine K) (P : W.Point) :
    ordinate (W⁄L) (Point.baseChange (W' := W) K L P) =
      (ordinate W P).map (algebraMap K L) := by
  cases P <;> rfl

/-- The full threshold of an already rational marking is unchanged by extending
    the coefficient field. This also allows the separating function to have
    coefficients anywhere in the extension. -/
theorem orbitSeparator_baseChange_iff [CharZero K] [CharZero L] (W : Affine K)
    (h₁ : W.a₁=0) (h₂ : W.a₂=0) (h₃ : W.a₃=0)
    (P : W.Point) (hp : addOrderOf P=7) (d : ℕ) :
    OrbitSeparator (W⁄L) (by change algebraMap K L W.a₁ = 0; rw [h₁,map_zero])
      (by change algebraMap K L W.a₂ = 0; rw [h₂,map_zero])
      (by change algebraMap K L W.a₃ = 0; rw [h₃,map_zero]) (Point.baseChange (W' := W) K L P) d ↔
      OrbitSeparator W h₁ h₂ h₃ P d := by
  let B := Point.baseChange (W' := W) K L
  have hb : Function.Injective B := Point.map_injective (W' := W) (Algebra.ofId K L)
  have hbp : addOrderOf (B P) = 7 := (addOrderOf_injective B hb P).trans hp
  rw [order_seven_minimum (W⁄L) _ _ _ (B P) hbp,order_seven_minimum W h₁ h₂ h₃ P hp]
  have hord (Q : W.Point) : ordinate (W⁄L) (B Q) = (ordinate W Q).map (algebraMap K L) :=
    ordinate_baseChange W Q
  have ho : ∀ Q R : W.Point, ordinate (W⁄L) (B Q) = ordinate (W⁄L) (B R) ↔
      ordinate W Q = ordinate W R := by
    intro Q R
    rw [hord,hord]
    exact (Option.map_injective (algebraMap K L).injective).eq_iff
  have he : ordinate (W⁄L) (B P) = ordinate (W⁄L) (2 • B P) ↔
      ordinate W P = ordinate W (2 • P) := by rw [← map_nsmul]; exact ho P (2 • P)
  simp only [he]

end OrbitSeven
