import KeyaiFormal.ProofsF2
import KeyaiFormal.ProofsC44B

/-! Agreement of a fixed Boolean response on the orbits of a cubic unit.
The input is uniform on the nonzero residues. True denotes label +1. -/

namespace OrbitSeven.CubicOrbitAgreement

open Finset KeyaiFormal

/-- Signed encoding of a Boolean answer, with true denoting the even label. -/
def signOf (b : Bool) : ℤ := if b then 1 else -1

/-- Count of correct answers on the nonzero canonical representatives. -/
def hits {n : ℕ} [NeZero n] (answer : ZMod n → Bool) : ℕ :=
  ((univ.erase (0 : ZMod n)).filter fun k => signOf (answer k) = sgn k).card

private theorem triple_le (b : Bool) {a c d : ℤ}
    (ha : a=1 ∨ a= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1) :
    (if signOf b=a then (1:ℤ) else 0) + (if signOf b=c then 1 else 0) +
      (if signOf b=d then 1 else 0) ≤ 2 + (if a=c ∧ c=d then 1 else 0) := by
  cases b <;> rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with rfl | rfl <;> norm_num [signOf]

/-- Any response constant on each orbit has at most two agreements on a
mixed triple. Monochromatic triples are counted by the existing J identity. -/
theorem agreement_le (n : ℕ) [Fact n.Prime] (hn : n ≠ 2)
    (lam : ZMod n) (hl : lam ^ 2 + lam + 1 = 0)
    (answer : ZMod n → Bool) (hinv : ∀ k, answer (lam*k)=answer k) :
    4*(hits answer : ℤ) ≤ 3*((n : ℤ)-1) + ∑ k ∈ univ.erase (0 : ZMod n), J lam k := by
  let t := univ.erase (0 : ZMod n)
  let good (k : ZMod n) : ℤ := if signOf (answer k) = sgn k then 1 else 0
  let flat (k : ZMod n) := sgn k = sgn (lam*k) ∧ sgn (lam*k) = sgn (lam^2*k)
  have h₀ : lam ≠ 0 := by rintro rfl; simp at hl
  have hcast : 1 ≤ n := (Fact.out : n.Prime).one_lt.le
  have ht : (t.card : ℤ) = (n:ℤ)-1 := by
    simp [t, card_erase_of_mem (mem_univ _), Nat.cast_sub hcast]
  have hg : ∑ k ∈ t, good k = (hits answer : ℤ) := by simp [good,t,hits,sum_boole]
  have hg₁ := ProofsF2.sum_mul_left lam h₀ good
  have hg₂ := ProofsF2.sum_mul_left (lam^2) (pow_ne_zero 2 h₀) good
  change ∑ k ∈ t, good (lam*k) = ∑ k ∈ t, good k at hg₁
  change ∑ k ∈ t, good (lam^2*k) = ∑ k ∈ t, good k at hg₂
  have bound : (∑ k ∈ t, (good k + good (lam*k) + good (lam^2*k))) ≤
      ∑ k ∈ t, (2 + if flat k then (1:ℤ) else 0) := by
    apply sum_le_sum
    intro k _
    have hinv₂ : answer (lam^2*k) = answer k := by
      rw [pow_two, mul_assoc, hinv, hinv]
    simpa only [good, flat, hinv, hinv₂] using
      triple_le (answer k) (ProofsF2.sgn_cases k)
        (ProofsF2.sgn_cases (lam*k)) (ProofsF2.sgn_cases (lam^2*k))
  rw [sum_add_distrib,sum_add_distrib,hg₁,hg₂,hg,sum_add_distrib,sum_const,sum_boole] at bound
  have balance := ProofsF2.jBalance n hn lam hl
  change 3*(∑ k ∈ t, J lam k) = 4*((t.filter flat).card : ℤ)-((n:ℤ)-1) at balance
  change 4*(hits answer : ℤ) ≤ 3*((n:ℤ)-1) + ∑ k ∈ t, J lam k
  simp only [nsmul_eq_mul,ht] at bound
  linarith

/-- A response may factor through any invariant observation; its codomain and
the complexity of the subsequent Boolean decision are unrestricted. -/
theorem observation_le {X : Type*} (n : ℕ) [Fact n.Prime] (hn : n ≠ 2)
    (lam : ZMod n) (hl : lam ^ 2 + lam + 1 = 0)
    (obs : ZMod n → X) (hinv : ∀ k, obs (lam*k) = obs k) (dec : X → Bool) :
    4*(hits (dec ∘ obs) : ℤ) ≤ 3*((n : ℤ)-1) + ∑ k ∈ univ.erase (0 : ZMod n), J lam k :=
  agreement_le n hn lam hl (dec ∘ obs) fun k => congrArg dec (hinv k)

/-- The zero coefficient of the normalized transform contains J(0)=1.
Keeping this summand gives an explicit agreement probability on nonzero
residues from the published mean-square estimate, for every admissible B. -/
theorem probability_le (n : ℕ) [Fact n.Prime] (hn : n ≠ 2)
    (lam : ZMod n) (hl : lam ^ 2 + lam + 1 = 0)
    (answer : ZMod n → Bool) (hinv : ∀ k, answer (lam*k)=answer k)
    (B : ℕ) (hB : 1 ≤ B) (hsize : 3 * (2*B+1)^2 < n) :
    (hits answer : ℝ) / (n-1 : ℝ) ≤ 3/4 +
      ((n:ℝ) * Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ)) - 1) /
        (4*(n-1 : ℝ)) := by
  let S : ℤ := ∑ k : ZMod n, J lam k
  have hnp : 1 < (n : ℝ) := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : n.Prime).ne_zero
  have hcast (k : ZMod n) : JC lam k = ((J lam k : ℤ) : ℂ) := by
    simp [JC,sigmaC,J,sgn]
  have hFT : (n:ℂ) * ft (JC lam) 0 = (S:ℂ) := by
    simp [ft, hcast, S, hnC]
  have hmass := ProofsC44B.jBalanceBound n hn lam hl B hB hsize
  have ub := Real.sqrt_nonneg ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ))
  have hu : 0 ≤ (3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ) := by positivity
  have hroot := Real.sq_sqrt hu
  have hrs : ‖ft (JC lam) 0‖ ≤ Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ)) := by
    nlinarith [norm_nonneg (ft (JC lam) 0)]
  have hle : (S:ℝ) ≤ (n:ℝ) * Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ)) := calc
    (S:ℝ) ≤ |(S:ℝ)| := le_abs_self _
    _ = ‖(S:ℂ)‖ := by simp
    _ = (n:ℝ) * ‖ft (JC lam) 0‖ := by rw [←hFT, norm_mul]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrs (by positivity)
  have hzero : J lam 0 = 1 := by simp [J,sgn]
  have hsum := (sum_erase_add (s:=univ) (J lam) (mem_univ (0 : ZMod n)))
  rw [hzero] at hsum
  change ∑ k ∈ univ.erase (0 : ZMod n), J lam k + 1 = S at hsum
  have hi := agreement_le n hn lam hl answer hinv
  have hi' : 4*(hits answer : ℤ) ≤ 3*((n : ℤ)-1) + S-1 := by linarith
  have hr : (4:ℝ)*(hits answer : ℝ) ≤ 3*((n : ℝ)-1) + (S:ℝ)-1 := by exact_mod_cast hi'
  have hd : (0:ℝ) < n-1 := by linarith
  apply (div_le_iff₀ hd).2
  rw [add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ (ne_of_gt hd)]
  linarith

/-- Accuracy including the origin. Even if its answer is correct outside
the orbit observation, it increases the successful count by at most one. -/
theorem full_probability_le (n : ℕ) [Fact n.Prime] (hn : n ≠ 2)
    (lam : ZMod n) (hl : lam ^ 2 + lam + 1 = 0)
    (answer : ZMod n → Bool) (hinv : ∀ k, answer (lam*k)=answer k)
    (B : ℕ) (hB : 1 ≤ B) (hsize : 3 * (2*B+1)^2 < n) :
    ((hits answer : ℝ) + 1) / n ≤ 3/4 +
      Real.sqrt ((3+Real.log (2*(B:ℝ)+1))^2 / (B:ℝ)) / 4 := by
  have h := probability_le n hn lam hl answer hinv B hB hsize
  have hnp : 1 < (n:ℝ) := by exact_mod_cast (Fact.out : n.Prime).one_lt
  have hd : (0:ℝ) < n-1 := by linarith
  have h' := (div_le_iff₀ hd).mp h
  rw [add_mul, div_mul_eq_div_div, div_mul_cancel₀ _ (ne_of_gt hd)] at h'
  apply (div_le_iff₀ (by linarith : 0<(n:ℝ))).mpr
  linarith

end OrbitSeven.CubicOrbitAgreement
