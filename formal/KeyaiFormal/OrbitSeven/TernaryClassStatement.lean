import KeyaiFormal.OrbitSeven.PartitionDiscrepancy

namespace OrbitSeven

/-- Exact upper bound and attainability for arbitrary Boolean decoders on
two equally sized lists of ternary observations. The numerical weights
are written explicitly so this specification can be audited on its own. -/
def TernaryScoreEnvelope : Prop :=
  ∀ {m : ℕ} (e o : Fin m → Option Bool),
    let weight : Option Bool → ℤ := fun c => match c with
      | none => 0
      | some false => 1
      | some true => -1
    let z := |PartitionDiscrepancy.disparity e o none|
    let C := |∑ i, (weight (e i) - weight (o i))|
    let U := max (2*z) (C+z)
    (∀ d : Option Bool → Bool, 2*(PairObservation.pairHits e o d : ℤ)-2*m ≤ U) ∧
    (∃ d : Option Bool → Bool, 2*(PairObservation.pairHits e o d : ℤ)-2*m = U)

end OrbitSeven
