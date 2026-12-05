import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace OrbitSeven.LargePrimeOrbit
variable {A : Type*} [AddCommGroup A] [Finite A] {n : ℕ}

/-- Two subgroups of the same prime order are equal when the ambient
finite abelian group has fewer than n² elements. -/
theorem unique_subgroup (prime : n.Prime) (small : Nat.card A < n^2)
    (H J : AddSubgroup A) (hH : Nat.card H=n) (hJ : Nat.card J=n) : H=J := by
  have divides : Nat.card ↥(H ⊓ J) ∣ n :=
    hH ▸ AddSubgroup.card_dvd_of_le (show H ⊓ J ≤ H from inf_le_left)
  rcases (Nat.dvd_prime prime).mp divides with one|full
  · have bot : H ⊓ J=⊥ := AddSubgroup.card_eq_one.mp one
    let f (z : H × J) : A := z.1 + z.2
    have inject : Function.Injective f := by
      rintro ⟨x,y⟩ ⟨u,v⟩ eq
      change (x:A)+(y:A)=(u:A)+(v:A) at eq
      have diff : (x:A)-u = (v:A)-y :=
        sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using eq)
      have hx : (x:A)-u ∈ H := H.sub_mem x.property u.property
      have hj : (x:A)-u ∈ J := diff ▸ J.sub_mem v.property y.property
      have both : (x:A)-u ∈ H ⊓ J := ⟨hx,hj⟩
      rw [bot,AddSubgroup.mem_bot] at both
      have xu := sub_eq_zero.mp both
      have vy : (v:A)=(y:A) := sub_eq_zero.mp (diff ▸ both)
      exact Prod.ext (Subtype.ext xu) (Subtype.ext vy.symm)
    have too := Nat.card_le_card_of_injective f inject
    rw [Nat.card_prod,hH,hJ,←pow_two] at too
    exact (small.not_ge too).elim
  · have eH : H ⊓ J=H := AddSubgroup.eq_of_le_of_card_ge inf_le_left (hH ▸ full.ge)
    have eJ : H ⊓ J=J := AddSubgroup.eq_of_le_of_card_ge inf_le_right (hJ ▸ full.ge)
    exact eH.symm.trans eJ

theorem prime_order_points (prime : n.Prime) (small : Nat.card A < n^2)
    (G P : A) (order : addOrderOf G=n) (porder : addOrderOf P=n) :
    P ∈ AddSubgroup.zmultiples G := by
  have eq := unique_subgroup prime small (AddSubgroup.zmultiples G) (AddSubgroup.zmultiples P)
    ((Nat.card_zmultiples G).trans order) ((Nat.card_zmultiples P).trans porder)
  rw [eq]
  exact AddSubgroup.mem_zmultiples P

/-- No assumption that G generates the entire rational point group is needed. -/
theorem automorphism_mem (prime : n.Prime) (small : Nat.card A < n^2)
    (G : A) (order : addOrderOf G=n) (ρ : A ≃+ A) :
    ρ G ∈ AddSubgroup.zmultiples G :=
  prime_order_points prime small G (ρ G) order
    ((addOrderOf_injective ρ.toAddMonoidHom ρ.injective G).trans order)

end OrbitSeven.LargePrimeOrbit
