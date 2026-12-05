import KeyaiFormal.ProofsWT
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
namespace OrbitSeven.BivariateBoolean
open Finset KeyaiFormal
variable {d e : ℕ} [NeZero d] [NeZero e]

/-- The normalized two-dimensional transform: first transform the rows,
then the columns, using a negative exponent for each analysis frequency. -/
def coeff (f : ZMod d × ZMod e → ℂ) (r : ZMod d × ZMod e) : ℂ :=
  ft (fun x => ft (fun y => f (x,y)) r.2) r.1

def mark (S : Finset (ZMod d × ZMod e)) (x : ZMod d × ZMod e) : ℂ :=
  if x∈S then 1 else 0

def density (S : Finset (ZMod d × ZMod e)) : ℝ := (S.card:ℝ)/(d*e:ℕ)

theorem inversion (f : ZMod d × ZMod e → ℂ) (x : ZMod d × ZMod e) :
    f x = ∑ r : ZMod d × ZMod e, coeff f r*
       (ZMod.stdAddChar (r.1*x.1)*ZMod.stdAddChar (r.2*x.2)) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  conv_lhs => rw [ProofsC44.inversion (fun y => f (x.1,y)) x.2]
  apply sum_congr rfl
  intro b _
  rw [ProofsC44.inversion (fun a => ft (fun y => f (a,y)) b) x.1, sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [coeff,mul_assoc]

theorem parseval (f : ZMod d × ZMod e → ℂ) :
    (∑ r, ‖coeff f r‖^2) = (1/((d*e:ℕ):ℝ))*(∑ x, ‖f x‖^2) := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [coeff,ProofsC44.parseval]
  rw [←mul_sum,sum_comm]
  simp_rw [ProofsC44.parseval]
  rw [←mul_sum,Fintype.sum_prod_type (f:=fun x => ‖f x‖^2),Nat.cast_mul]
  ring

theorem at_zero (S : Finset (ZMod d × ZMod e)) :
    coeff (mark S) 0 = (density S:ℂ) := by
  unfold coeff
  simp only [Prod.fst_zero,Prod.snd_zero,ProofsC44.ft_eq,zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one]
  rw [←mul_sum,←Fintype.sum_prod_type]
  simp [mark,density,div_eq_mul_inv]
  ring

theorem energy (S : Finset (ZMod d × ZMod e)) :
    (∑ r ∈ univ.erase (0:ZMod d × ZMod e), ‖coeff (mark S) r‖^2) = density S*(1-density S) := by
  have source : (∑ x : ZMod d × ZMod e, ‖mark S x‖^2)=(S.card:ℝ) := by
    calc
      _ = ∑ x : ZMod d × ZMod e, (if x∈S then 1 else 0 : ℝ) := by
        apply sum_congr rfl
        intro x _
        by_cases h : x∈S <;> simp [mark,h]
      _ = _ := by simp
  have pr := parseval (mark S)
  have z : ‖coeff (mark S) 0‖=density S := by
    rw [at_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    unfold density
    positivity
  rw [←sum_erase_add univ _ (mem_univ (0:ZMod d × ZMod e)),z,source,one_div,←div_eq_inv_mul] at pr
  change _+density S^2=density S at pr
  linarith

/-- Only the joint zero frequency is removed: both axes are included.
The checker makes no assumption on coprimality or on the density. -/
def BivariateBooleanMass : Prop :=
  ∀ (d e : ℕ) [NeZero d] [NeZero e] (S : Finset (ZMod d × ZMod e)),
    let D : ℝ := (d*e:ℕ)
    let α := density S
    (∑ r ∈ univ.erase (0:ZMod d × ZMod e), ‖coeff (mark S) r‖) ≤ Real.sqrt ((D-1)*α*(1-α)) ∧
      Real.sqrt ((D-1)*α*(1-α)) ≤ Real.sqrt (D-1)/2

theorem bivariate_boolean_mass : BivariateBooleanMass := by
  intro d e _ _ S
  dsimp only
  have de : 1 ≤ d*e := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d)) (Nat.pos_of_ne_zero (NeZero.ne e))
  have pos : (0:ℝ) ≤ ((d*e:ℕ):ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast de)
  have c : ((univ.erase (0:ZMod d × ZMod e)).card:ℝ)=((d*e:ℕ):ℝ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_prod,ZMod.card,ZMod.card,
      Nat.cast_sub de,Nat.cast_one]
  constructor
  · apply Real.le_sqrt_of_sq_le
    have cs := sq_sum_le_card_mul_sum_sq (s:=univ.erase (0:ZMod d × ZMod e)) (f:=fun r => ‖coeff (mark S) r‖)
    rwa [c,energy,←mul_assoc] at cs
  · calc
      _ ≤ Real.sqrt ((((d*e:ℕ):ℝ)-1) * (1/4)) := by
        apply Real.sqrt_le_sqrt
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (density S-1/2)]) pos
      _ = _ := by rw [Real.sqrt_mul pos,Real.sqrt_div (by positivity : (0:ℝ)≤1)]; norm_num; ring

end OrbitSeven.BivariateBoolean
