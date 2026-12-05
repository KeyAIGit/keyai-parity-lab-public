import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace OrbitSeven.PairObservation

/-- The first member of each ordered pair has label false and the second true.
The two inputs to the decoder may carry values of an arbitrary common type. -/
def pairHits {ι α : Type*} [Fintype ι] (left right : ι → α) (decode : α → Bool) : ℕ :=
  ∑ i, ((if decode (left i) = false then 1 else 0) +
        (if decode (right i) = true then 1 else 0))

/-- An identical observation on the two members can give only one hit,
irrespective of the decoder. -/
theorem hits_le_pairs_add_discordant {ι α : Type*} [Fintype ι] [DecidableEq α]
    (left right : ι → α) (decode : α → Bool) :
    pairHits left right decode ≤ Fintype.card ι +
      (Finset.univ.filter (fun i => left i ≠ right i)).card := by
  unfold pairHits
  calc
    _ ≤ ∑ i, (1 + (if left i ≠ right i then 1 else 0) : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases eq : left i = right i
      · rw [eq]; cases decode (right i) <;> simp
      · cases decode (left i) <;> cases decode (right i) <;> simp [eq]
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_boole]
      simp

/-- The member of a discordant pair whose observation is in the accepted set
has value in the one-sided difference. Fixed points of the involution (for
instance, a single self-paired pole symbol) contribute no discordance.
The fibre bound here counts both members of every labelled pair. -/
theorem one_sided_fibre_bound {ι α : Type*} [Fintype ι] [DecidableEq α]
    (v : ι → Bool → α) (τ : α → α) (inv : Function.Involutive τ)
    (equiv : ∀ i, v i true = τ (v i false)) (S : Finset α) (d : ℕ)
    (bd : ∀ a ∈ S \ S.image τ,
      (Finset.univ.filter (fun j : ι × Bool => v j.1 j.2 = a)).card ≤ d)
    (decode : Bool → Bool) (origin : Bool) :
    let left (i : ι) := decide (v i false ∈ S)
    let right (i : ι) := decide (v i true ∈ S)
    let discord := (Finset.univ.filter (fun i => left i ≠ right i)).card
    let gap := d * (S \ S.image τ).card
    discord ≤ gap ∧ pairHits left right decode ≤ Fintype.card ι + gap ∧
      pairHits left right decode + (if origin = false then 1 else 0) ≤ Fintype.card ι + 1 + gap := by
  classical
  let D := Finset.univ.filter (fun i => decide (v i false ∈ S) ≠ decide (v i true ∈ S))
  let B := S \ S.image τ
  let fib (a : α) := Finset.univ.filter (fun j : ι × Bool => v j.1 j.2 = a)
  let pick (i : ι) : ι × Bool := (i,if v i false ∈ S then false else true)
  have image_iff (a : α) : a ∈ S.image τ ↔ τ a ∈ S := by
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rwa [inv z]
    · intro h
      exact Finset.mem_image.mpr ⟨τ a,h,inv a⟩
  have into : Set.MapsTo pick D (B.biUnion fib) := by
    intro i hi
    have diff := (Finset.mem_filter.mp hi).2
    by_cases l : v i false ∈ S
    · have r : v i true ∉ S := fun h => diff (by simp [l,h])
      have atB : v i false ∈ B := Finset.mem_sdiff.mpr ⟨l,fun h => r ((equiv i) ▸ (image_iff _).mp h)⟩
      exact Finset.mem_biUnion.mpr ⟨_,atB,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [pick,l]⟩⟩
    · have r : v i true ∈ S := by
        by_contra h
        exact diff (by simp [l,h])
      have atB : v i true ∈ B := Finset.mem_sdiff.mpr ⟨r,fun h => l (by
        have t := (image_iff _).mp h
        rwa [equiv i,inv] at t)⟩
      exact Finset.mem_biUnion.mpr ⟨_,atB,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [pick,l]⟩⟩
  have bound : D.card ≤ d * B.card := calc
    D.card ≤ (B.biUnion fib).card := Finset.card_le_card_of_injOn pick into
      (fun _ _ _ _ e => congrArg Prod.fst e)
    _ ≤ ∑ a ∈ B, (fib a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ B, d := Finset.sum_le_sum bd
    _ = d*B.card := by simp [Nat.mul_comm]
  dsimp only
  have h := hits_le_pairs_add_discordant (fun i => decide (v i false ∈ S))
    (fun i => decide (v i true ∈ S)) decode
  change _ ≤ Fintype.card ι + D.card at h
  have whole := h.trans (Nat.add_le_add_left bound _)
  change _ ≤ d * B.card ∧ _ ≤ _ + d * B.card ∧ _ ≤ _ + 1 + d * B.card
  exact ⟨bound,whole,by split_ifs <;> omega⟩

/-- Arbitrary target sets, including infinite sets. Only the one-sided
boundary *on observed values* enters this bound. -/
theorem arbitrary_target_bound {ι α : Type*} [Fintype ι] [DecidableEq α]
    (v : ι → Bool → α) (τ : α → α) (inv : Function.Involutive τ)
    (equiv : ∀ i, v i true = τ (v i false)) (S : Set α) [DecidablePred (· ∈ S)]
    (d : ℕ) (bd : ∀ a, a ∈ S → τ a ∉ S →
      (Finset.univ.filter (fun j : ι × Bool => v j.1 j.2 = a)).card ≤ d)
    (decode : Bool → Bool) (origin : Bool) :
    let observed := (Finset.univ : Finset (ι × Bool)).image (fun j => v j.1 j.2)
    let boundary := observed.filter (fun a => a ∈ S ∧ τ a ∉ S)
    let left (i : ι) := decide (v i false ∈ S)
    let right (i : ι) := decide (v i true ∈ S)
    (Finset.univ.filter (fun i => left i ≠ right i)).card ≤ d * boundary.card ∧
      pairHits left right decode ≤ Fintype.card ι + d * boundary.card ∧
      pairHits left right decode + (if origin = false then 1 else 0) ≤ Fintype.card ι + 1 + d * boundary.card := by
  classical
  let V := (Finset.univ : Finset (ι × Bool)).image (fun j => v j.1 j.2)
  let A := V.filter (fun a => a ∈ S)
  have seen (i : ι) (b : Bool) : v i b ∈ V :=
    Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩
  have closed {a : α} (h : a ∈ V) : τ a ∈ V := by
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    cases b
    · rw [←equiv]; exact seen _ _
    · rw [equiv,inv]; exact seen _ _
  have aim (a : α) : a ∈ A.image τ ↔ τ a ∈ A := by
    constructor
    · rintro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      rwa [inv z]
    · exact fun h => Finset.mem_image.mpr ⟨τ a,h,inv a⟩
  have edge : A \ A.image τ = V.filter (fun a => a ∈ S ∧ τ a ∉ S) := by
    ext a
    simp only [Finset.mem_sdiff,aim,A,Finset.mem_filter]
    exact ⟨fun ⟨⟨hv,hs⟩,n⟩ => ⟨hv,hs,fun t => n ⟨closed hv,t⟩⟩,
      fun ⟨hv,hs,n⟩ => ⟨⟨hv,hs⟩,fun t => n t.2⟩⟩
  have onMarks (i : ι) (b : Bool) : v i b ∈ A ↔ v i b ∈ S := by simp [A,seen]
  have cap (a : α) (h : a ∈ A \ A.image τ) := by
    rw [edge] at h
    exact bd a (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h).2.2
  have result := one_sided_fibre_bound v τ inv equiv A d cap decode origin
  simpa only [edge,onMarks] using result

end OrbitSeven.PairObservation
