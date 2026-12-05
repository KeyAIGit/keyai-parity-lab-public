import KeyaiFormal.OrbitSeven.CyclicIntervalDiscrepancy

namespace OrbitSeven
open Finset KeyaiFormal IntervalFourier RectangleTransfer

def FieldIntervalMass : Prop :=
  ∀ p : ℕ, ∀ [NeZero p] (a : ZMod p) (s : ℕ), s≤p →
    (∑ j ∈ univ.erase (0 : ZMod p), ‖ft (indicator p a s) j‖) ≤ 1+Real.log p

def OrdinateIntervalTransfer : Prop :=
  ∀ {n p : ℕ} [NeZero n] [NeZero p], Odd n →
    ∀ (Y : ZMod n → ZMod p) (a : ZMod p) (s : ℕ), s≤p →
    ∀ C : ℝ, 0≤C → (∀ v : ZMod p, v≠0 → ∀ j, ‖twistedSum Y v j‖ ≤ C) →
    ‖∑ k ∈ univ.erase (0 : ZMod n), indicator p a s (Y k)*sigmaC k‖ ≤
      C*(1+Real.log p)*(2+Real.log n)

def CoordinateRectangleTransfer : Prop :=
  ∀ {n p : ℕ} [NeZero n] [NeZero p], Odd n →
    ∀ (X Y : ZMod n → ZMod p) (a b : ZMod p) (s t : ℕ), s≤p → t≤p →
    ∀ C : ℝ, 0≤C →
    (∀ u v : ZMod p, u≠0 ∨ v≠0 → ∀ j, ‖moment X Y u v j‖ ≤ C) →
    ‖∑ k ∈ univ.erase (0 : ZMod n), (indicator p a s (X k)*indicator p b t (Y k))*sigmaC k‖ ≤
      (2+Real.log p)^2*(C*(2+Real.log n))

end OrbitSeven
