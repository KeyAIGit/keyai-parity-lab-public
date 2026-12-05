import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import KeyaiFormal.ProofsC44

noncomputable section
open Finset Complex
namespace OrbitSeven.IntervalFourier

/-- Normalized positive-frequency coefficient of an interval starting at a;
for L≤p the points in this sum are precisely the interval, counted once. -/
def intervalCoeff (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (k : ZMod p) : ℂ :=
  (∑ j ∈ range L, ZMod.stdAddChar (k*(a+(j:ZMod p)))) / (p:ℂ)

private theorem geo_norm (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (k : ZMod p) :
    ‖intervalCoeff p a L k‖ * (p:ℝ) * ‖ZMod.stdAddChar k-1‖ ≤ 2 := by
  let z := ZMod.stdAddChar k
  have term (j:ℕ) : ZMod.stdAddChar (k*(a+(j:ZMod p))) = ZMod.stdAddChar (k*a)*z^j := by
    rw [mul_add,AddChar.map_add_eq_mul,←AddChar.map_nsmul_eq_pow]
    congr 1
    rw [nsmul_eq_mul,mul_comm]
  have pR : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have z1 : ‖z‖=1 := Circle.norm_coe _
  have za : ‖ZMod.stdAddChar (k*a)‖=1 := Circle.norm_coe _
  unfold intervalCoeff
  simp_rw [term]
  rw [←mul_sum,norm_div,norm_mul,za,one_mul,Complex.norm_natCast,div_mul_cancel₀ _ pR.ne']
  change ‖∑ j ∈ range L,z^j‖ * ‖z-1‖ ≤ 2
  rw [←norm_mul,geom_sum_mul]
  have b := norm_sub_le (z^L) 1
  simpa only [norm_pow,z1,one_pow,norm_one,one_add_one_eq_two] using b

private theorem denominator_bound (p j : ℕ) [NeZero p] (hj : 0<j) (hp : j<p) :
    4*(min j (p-j) : ℕ) ≤ (p:ℝ) * ‖ZMod.stdAddChar (j:ZMod p)-1‖ := by
  have pR : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have jR : (0:ℝ)<j := by exact_mod_cast hj
  have ep : ZMod.stdAddChar (j:ZMod p) = exp (I*((2*Real.pi*(j:ℝ)/(p:ℝ):ℝ):ℂ)) := by
    have e := ZMod.stdAddChar_coe (N:=p) (j:ℤ)
    push_cast at e ⊢
    rw [e]
    congr 1; ring
  let x := Real.pi*(j:ℝ)/p
  have norm : ‖ZMod.stdAddChar (j:ZMod p)-1‖ = 2*|Real.sin x| := by
    rw [ep,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    congr 2
    dsimp only [x]
    ring
  rw [norm]
  have jordan {k : ℕ} (hs : 2*k≤p) :
      2*(k:ℝ) ≤ (p:ℝ)*|Real.sin (Real.pi*(k:ℝ)/p)| := by
    have le : (2:ℝ)*k ≤ p := by exact_mod_cast hs
    have angle : Real.pi * (k:ℝ) / p ≤ Real.pi/2 := by
      rw [div_le_div_iff₀ pR (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left le Real.pi_pos.le]
    have sin := (Real.mul_le_sin (by positivity) angle).trans (le_abs_self _)
    have e : 2/Real.pi*(Real.pi*(k:ℝ)/p) = 2*k/p := by field_simp
    rw [e,div_le_iff₀ pR] at sin
    linarith
  by_cases low : j≤p-j
  · rw [min_eq_left low]
    have b := jordan (k:=j) (by omega)
    dsimp only [x]; linarith
  · rw [min_eq_right (by omega : p-j≤j)]
    have b := jordan (k:=p-j) (by omega)
    have aeq : Real.pi*((p-j:ℕ):ℝ)/p=Real.pi-x := by
      rw [Nat.cast_sub hp.le]
      dsimp only [x]
      field_simp
    rw [aeq,Real.sin_pi_sub] at b
    linarith

theorem coefficient_le (p : ℕ) [NeZero p] (a : ZMod p) (L j : ℕ) (hj : 0<j) (hp : j<p) :
    ‖intervalCoeff p a L (j:ZMod p)‖ ≤ 1/(2*(min j (p-j) : ℕ)) := by
  have low := denominator_bound p j hj hp
  have upper := geo_norm p a L (j:ZMod p)
  have hpos : 0 < min j (p-j) := lt_min hj (Nat.sub_pos_of_lt hp)
  apply (le_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left low (norm_nonneg (intervalCoeff p a L (j:ZMod p)))
  nlinarith

/-- Every nonzero frequency, enumerated by its unique representative 1≤j<p.
The factor 1/p is included in each coefficient. The estimate is uniform in
the starting residue and in the interval length. -/
theorem nonzero_mass_le (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) :
    (∑ j ∈ Ico 1 p, ‖intervalCoeff p a L (j:ZMod p)‖) ≤ 1+Real.log p := by
  let f (j:ℕ) := ((j:ℝ)⁻¹)/2
  have bound (j:ℕ) (h : j∈Ico 1 p) :
      ‖intervalCoeff p a L (j:ZMod p)‖ ≤ f j + f (p-j) := by
    obtain ⟨h1,hp⟩ := mem_Ico.mp h
    have b := coefficient_le p a L j (by omega) hp
    by_cases lo : j≤p-j
    · rw [min_eq_left lo] at b
      exact b.trans (by dsimp [f]; rw [one_div,mul_inv_rev]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) (p-j))])
    · rw [min_eq_right (by omega : p-j≤j)] at b
      exact b.trans (by dsimp [f]; rw [one_div,mul_inv_rev]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) j)])
  have reflected := sum_Ico_reflect f 1 (m:=p) (n:=p) (Nat.le_succ p)
  rw [show p+1-p=1 by omega,show p+1-1=p by omega] at reflected
  have harm : (∑ j ∈ Ico 1 p,(j:ℝ)⁻¹) ≤ harmonic p := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast]
    apply sum_le_sum_of_subset_of_nonneg (fun j hj => mem_Icc.mpr ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.le⟩)
    intro j _ _; positivity
  calc
    (∑ j ∈ Ico 1 p, ‖intervalCoeff p a L (j:ZMod p)‖) ≤ ∑ j ∈ Ico 1 p,(f j + f (p-j)) :=
      sum_le_sum bound
    _ = ∑ j ∈ Ico 1 p,(j:ℝ)⁻¹ := by
      rw [sum_add_distrib,reflected]
      dsimp only [f]
      rw [←sum_div]
      ring
    _ ≤ harmonic p := harm
    _ ≤ 1+Real.log p := harmonic_le_one_add_log p


/-- Indicator of the translated interval, including wrap-around, as an
ordinary function rather than a sum with multiplicities. -/
def indicator (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (x : ZMod p) : ℂ :=
  if x ∈ (range L).image (fun j : ℕ => a+(j:ZMod p)) then 1 else 0

theorem ft_indicator (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (hL : L≤p) (k : ZMod p) :
    KeyaiFormal.ft (indicator p a L) k = intervalCoeff p a L (-k) := by
  classical
  let S := (range L).image (fun j:ℕ => a+(j:ZMod p))
  let v (x:ZMod p) := ZMod.stdAddChar (-(k*x))
  have red : (∑ x : ZMod p, indicator p a L x * v x)=∑ x ∈ S,v x := by
    rw [←sum_subset (subset_univ S) (f:=fun x => indicator p a L x * v x)
      (fun x _ no => by simp [indicator,show x∉(range L).image (fun j:ℕ=> a+(j:ZMod p)) from no])]
    exact sum_congr rfl fun x hx => by simp [indicator,show x∈(range L).image (fun j:ℕ=> a+(j:ZMod p)) from hx]
  have inj : Set.InjOn (fun j:ℕ => a+(j:ZMod p)) (range L : Set ℕ) := by
    intro i hi j hj eq
    have e := congrArg ZMod.val (add_left_cancel eq)
    simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hi) hL),
           ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hj) hL)] using e
  rw [KeyaiFormal.ProofsC44.ft_eq]
  change (1/(p:ℂ)) * (∑ x : ZMod p,indicator p a L x * v x)=_
  rw [red,show (∑ x∈S,v x)=∑ j∈range L,v (a+(j:ZMod p)) from sum_image inj]
  simp only [v,intervalCoeff,neg_mul,div_eq_mul_inv,one_mul,mul_comm (p:ℂ)⁻¹]

/-- Bound on all nonzero frequencies in the published normalized Fourier
convention, for every offset and every length from zero to p. -/
theorem ft_nonzero_mass_le (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (hL : L≤p) :
    (∑ k ∈ univ.erase (0:ZMod p), ‖KeyaiFormal.ft (indicator p a L) k‖) ≤ 1+Real.log p := by
  simp_rw [ft_indicator p a L hL]
  convert nonzero_mass_le p a L using 1
  refine sum_nbij (fun k : ZMod p => (-k).val) ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_Ico.mpr ⟨ZMod.val_pos.mpr (neg_ne_zero.mpr (mem_erase.mp hk).1),ZMod.val_lt _⟩
  · intro i _ j _ e
    exact neg_injective (ZMod.val_injective p e)
  · intro j hj
    obtain ⟨h,lt⟩ := mem_Ico.mp hj
    have vv := ZMod.val_natCast_of_lt lt
    have nz : (j:ZMod p)≠0 := by
      intro bad
      rw [bad,ZMod.val_zero] at vv
      omega
    exact ⟨-(j:ZMod p),mem_erase.mpr ⟨neg_ne_zero.mpr nz,mem_univ _⟩,by simpa using vv⟩
  · intro k _; simp

theorem ft_zero (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (hL : L≤p) :
    KeyaiFormal.ft (indicator p a L) 0 = (L:ℂ)/p := by
  rw [ft_indicator p a L hL]
  simp [intervalCoeff]

theorem ft_total_mass_le (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) (hL : L≤p) :
    (∑ k : ZMod p, ‖KeyaiFormal.ft (indicator p a L) k‖) ≤ 2+Real.log p := by
  have h := ft_nonzero_mass_le p a L hL
  have z : ‖KeyaiFormal.ft (indicator p a L) 0‖ ≤ 1 := by
    rw [ft_zero p a L hL,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast hL) (by positivity)
  rw [←sum_erase_add univ _ (mem_univ (0:ZMod p))]
  linarith

end OrbitSeven.IntervalFourier
