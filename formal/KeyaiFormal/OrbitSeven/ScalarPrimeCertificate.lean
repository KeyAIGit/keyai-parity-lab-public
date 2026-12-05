import KeyaiFormal.OrbitSeven.StandardOrderConsequences
import Mathlib.NumberTheory.LucasPrimality

/-! Lucas certificates for the published scalar order. The splitting factors
are drawn from the [SafeCurves primality archive](https://safecurves.cr.yp.to/primeproofs.html). The proof checks
the products, primality of every listed factor, and binary modular powers
in the kernel. The finite field and elliptic-curve point operations are
unused by these certificates. -/
namespace OrbitSeven.ScalarPrimeCertificate

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

private theorem pow_binary {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    a^k = npowBinRec k a := by
  induction k with
  | zero => rw [pow_zero,npowBinRec_zero]
  | succ k ih => rw [pow_succ,npowBinRec_succ,ih]

private theorem prime_in {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (pr : ∀ r ∈ f, r.Prime) (hd : q ∣ f.prod) : q ∈ f := by
  induction f with
  | nil => simp [hq.ne_one] at hd
  | cons r rs ih =>
    have hr := pr r (by simp)
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime hr).mp h).resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => pr s (by simp [hs])) h))

private theorem lucas {p : ℕ} (a : ZMod p) (f : List ℕ)
    (pr : ∀ r ∈ f, r.Prime) (fac : f.prod = p-1)
    (fermat : npowBinRec (p-1) a=1)
    (proper : f.all (fun r => decide (npowBinRec ((p-1)/r) a ≠ 1))=true) :
    p.Prime := by
  apply lucas_primality p a ((pow_binary _ _).trans fermat)
  intro q hq hd
  have mem := prime_in hq f pr (fac ▸ hd)
  rw [pow_binary]
  exact of_decide_eq_true ((List.all_eq_true.mp proper) q mem)

private theorem prime_16699 : Nat.Prime 16699 := by
  apply lucas (3:ZMod 16699) [2, 3, 11, 11, 23]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_28181 : Nat.Prime 28181 := by
  apply lucas (2:ZMod 28181) [2, 2, 5, 1409]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_85831 : Nat.Prime 85831 := by
  apply lucas (3:ZMod 85831) [2, 3, 5, 2861]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_120233 : Nat.Prime 120233 := by
  apply lucas (3:ZMod 120233) [2, 2, 2, 7, 19, 113]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_305873 : Nat.Prime 305873 := by
  apply lucas (3:ZMod 305873) [2, 2, 2, 2, 7, 2731]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_1627771 : Nat.Prime 1627771 := by
  apply lucas (3:ZMod 1627771) [2, 3, 5, 29, 1871]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_4681609 : Nat.Prime 4681609 := by
  apply lucas (23:ZMod 4681609) [2, 2, 2, 3, 97, 2011]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_44706919 : Nat.Prime 44706919 := by
  apply lucas (6:ZMod 44706919) [2, 3, 797, 9349]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  · decide
  · decide
  · decide

private theorem prime_545358713 : Nat.Prime 545358713 := by
  apply lucas (5:ZMod 545358713) [2, 2, 2, 41, 59, 28181]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_28181 | norm_num
  · decide
  · decide
  · decide

private theorem prime_297159362677 : Nat.Prime 297159362677 := by
  apply lucas (2:ZMod 297159362677) [2, 2, 3, 3, 11, 461, 1627771]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_1627771 | norm_num
  · decide
  · decide
  · decide

private theorem prime_107361793816595537 : Nat.Prime 107361793816595537 := by
  apply lucas (3:ZMod 107361793816595537) [2, 2, 2, 2, 16699, 85831, 4681609]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_16699 | exact prime_85831 | exact prime_4681609 | norm_num
  · decide
  · decide
  · decide

private theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 := by
  apply lucas (3:ZMod 174723607534414371449) [2, 2, 2, 17, 59, 4051, 120233, 44706919]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_120233 | exact prime_44706919 | norm_num
  · decide
  · decide
  · decide

private theorem prime_29047611873442575647497758179 : Nat.Prime 29047611873442575647497758179 := by
  apply lucas (2:ZMod 29047611873442575647497758179) [2, 293, 305873, 545358713, 297159362677]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_305873 | exact prime_545358713 | exact prime_297159362677 | norm_num
  · decide
  · decide
  · decide

private theorem prime_341948486974166000522343609283189 : Nat.Prime 341948486974166000522343609283189 := by
  apply lucas (2:ZMod 341948486974166000522343609283189) [2, 2, 3, 3, 3, 109, 29047611873442575647497758179]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_29047611873442575647497758179 | norm_num
  · decide
  · decide
  · decide

private theorem prime_115792089237316195423570985008687907852837564279074904382605163141518161494337 : Nat.Prime 115792089237316195423570985008687907852837564279074904382605163141518161494337 := by
  apply lucas (7:ZMod 115792089237316195423570985008687907852837564279074904382605163141518161494337) [2, 2, 2, 2, 2, 2, 3, 149, 631, 107361793816595537, 174723607534414371449, 341948486974166000522343609283189]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime_107361793816595537 | exact prime_174723607534414371449 | exact prime_341948486974166000522343609283189 | norm_num
  · decide
  · decide
  · decide

/-- Primality of the exact public scalar-order integer in the trusted
parameter module. -/
theorem scalar_order_prime : StandardOrder.n.Prime := prime_115792089237316195423570985008687907852837564279074904382605163141518161494337

end OrbitSeven.ScalarPrimeCertificate
