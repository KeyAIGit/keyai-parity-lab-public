import KeyaiFormal.OrbitSeven.IntervalFourierMass
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Finset Complex KeyaiFormal
namespace OrbitSeven.OffGrid
open IntervalFourier
variable (p : ℕ) [NeZero p]

/-- Restriction of an arbitrary real frequency to the canonical representatives. -/
def wave (θ : ℝ) (x : ZMod p) : ℂ := exp (I*((2*Real.pi*θ*x.val : ℝ):ℂ))

private theorem prefix_value (j : ℕ) (h : j≤p) (x : ZMod p) :
    indicator p 0 j x = if x.val<j then 1 else 0 := by
  have iff' : x ∈ (range j).image (fun i:ℕ => (0:ZMod p)+i) ↔ x.val<j := by
    constructor
    · rintro hx
      obtain ⟨i,hi,e⟩ := mem_image.mp hx
      rw [←e,zero_add,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h)]
      exact mem_range.mp hi
    · intro hx
      exact mem_image.mpr ⟨x.val,mem_range.mpr hx,by simp⟩
  simp only [indicator,iff']

private theorem telescope (u : ℕ → ℂ) (x : ZMod p) :
    u x.val = u p * indicator p 0 p x + ∑ j∈range p,(u j-u (j+1))*indicator p 0 (j+1) x := by
  rw [prefix_value p p le_rfl x,if_pos (ZMod.val_lt x),mul_one]
  have rewrite_sum : (∑ j∈range p,(u j-u (j+1))*indicator p 0 (j+1) x) =
      ∑ j∈Ico x.val p,(u j-u (j+1)) := by
    have sets : (range p).filter (fun j => x.val<j+1)=Ico x.val p := by ext j; simp; omega
    rw [←sets,sum_filter]
    apply sum_congr rfl
    intro j hj
    rw [prefix_value p (j+1) (mem_range.mp hj) x]
    split <;> simp
  rw [rewrite_sum,sum_Ico_eq_sub _ (ZMod.val_lt x).le,sum_range_sub',sum_range_sub']
  abel

private theorem ft_decompose (u : ℕ → ℂ) (k : ZMod p) :
    ft (fun x:ZMod p => u x.val) k = u p * ft (indicator p 0 p) k +
      ∑ j∈range p,(u j-u (j+1))*ft (indicator p 0 (j+1)) k := by
  simp only [ProofsC44.ft_eq]
  let v (x:ZMod p) := ZMod.stdAddChar (-(k*x))
  change 1/(p:ℂ) * (∑ x:ZMod p, u x.val*v x) = _
  conv_lhs => enter [2,2,x,1]; rw [telescope p u x]
  simp only [add_mul,sum_mul,sum_add_distrib]
  conv_lhs => enter [2,2]; rw [sum_comm]
  simp only [mul_add,mul_sum,v]
  ring_nf

private theorem point_variation (θ : ℝ) (j : ℕ) :
    ‖exp (I*((2*Real.pi*θ*j:ℝ):ℂ))-exp (I*((2*Real.pi*θ*(j+1):ℝ):ℂ))‖ ≤ |2*Real.pi*θ| := by
  let y := (2*Real.pi*θ*j:ℝ)
  let z := (2*Real.pi*θ:ℝ)
  have h : exp (I*((2*Real.pi*θ*(j+1):ℝ):ℂ)) = exp (I*(y:ℂ))*exp (I*(z:ℂ)) := by
    rw [←exp_add]; congr 1; dsimp [y,z]; push_cast; ring
  rw [h]
  change ‖exp (I*(y:ℂ)) - exp (I*(y:ℂ))*exp (I*(z:ℂ))‖ ≤ _
  rw [norm_sub_rev,←mul_sub_one,norm_mul]
  rw [mul_comm I (y:ℂ),norm_exp_ofReal_mul_I,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem small_mass (s : ℝ) (hs : 0 ≤ s) (sp : s*p≤1) :
    (∑ k:ZMod p, ‖ft (wave p s) k‖) ≤ (1+2*Real.pi)*(2+Real.log p) := by
  let u (j:ℕ) := exp (I*((2*Real.pi*s*j:ℝ):ℂ))
  let b := 2+Real.log p
  let d (j:ℕ) := ‖u j-u (j+1)‖
  have ub : ‖u p‖=1 := by dsimp only [u]; rw [mul_comm, norm_exp_ofReal_mul_I]
  have dif (j:ℕ) : d j ≤ 2*Real.pi*s := by
    simpa only [d,u,Nat.cast_add,Nat.cast_one,abs_of_nonneg (by positivity : 0≤2*Real.pi*s)] using point_variation s j
  have variation := sum_le_sum (s:=range p) (fun j _ => dif j)
  simp only [sum_const,card_range,nsmul_eq_mul] at variation
  have phase : (p:ℝ)*(2*Real.pi*s) ≤ 2*Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_left sp (show 0≤2*Real.pi by positivity)]
  have lpos : 0≤b := by
    dsimp [b]
    have one : (1:ℝ)≤p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    linarith [Real.log_nonneg one]
  have summand (k:ZMod p) : ‖ft (wave p s) k‖ ≤ ‖ft (indicator p 0 p) k‖ +
      ∑ j∈range p, d j*‖ft (indicator p 0 (j+1)) k‖ := by
    change ‖ft (fun x:ZMod p => u x.val) k‖ ≤ _
    rw [ft_decompose]
    exact (norm_add_le ..).trans (add_le_add (by rw [norm_mul,ub,one_mul])
      ((norm_sum_le _ _).trans_eq (sum_congr rfl (fun _ _ => norm_mul ..))))
  have h := sum_le_sum (s:=univ) (fun k _ => summand k)
  rw [sum_add_distrib] at h
  conv at h => rhs; enter [2]; rw [sum_comm]
  simp_rw [←mul_sum] at h
  have main (j:ℕ) (hj:j∈range p) :
      d j * (∑ k:ZMod p,‖ft (indicator p 0 (j+1)) k‖) ≤ d j*b :=
    mul_le_mul_of_nonneg_left (ft_total_mass_le p 0 (j+1) (mem_range.mp hj)) (norm_nonneg _)
  have q := sum_le_sum main
  rw [←sum_mul] at q
  exact h.trans ((add_le_add (ft_total_mass_le p 0 p le_rfl) q).trans (by
    dsimp only [b] at *
    nlinarith [mul_le_mul_of_nonneg_right (variation.trans phase) lpos]))

private theorem wave_decompose (θ s : ℝ) (a : ℤ) (eq : θ=(a:ℝ)/p+s) (x : ZMod p) :
    wave p θ x = ZMod.stdAddChar ((a:ZMod p)*x)*wave p s x := by
  have e := ZMod.stdAddChar_coe (N:=p) (a*(x.val:ℤ))
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at e
  rw [e,wave,wave,←exp_add,eq]
  congr 1
  push_cast
  ring

private theorem ft_modulated (a : ZMod p) (f : ZMod p → ℂ) (k : ZMod p) :
    ft (fun x => ZMod.stdAddChar (a*x)*f x) k = ft f (k-a) := by
  simp only [ProofsC44.ft_eq]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [show -((k-a)*x)=a*x+ -(k*x) by ring,AddChar.map_add_eq_mul]
  ring

/-- Uniform Fourier ℓ¹ bound for restriction of any real frequency,
including off-grid and grid frequencies. No assumptions on the offset. -/
theorem wave_mass (θ : ℝ) :
    (∑ k:ZMod p, ‖ft (wave p θ) k‖) ≤ 8*(2+Real.log p) := by
  let a : ℤ := ⌊θ*p⌋
  let s := Int.fract (θ*p) / p
  have pr : (0:ℝ)<p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have sp : s*p ≤ 1 := by dsimp only [s]; rw [div_mul_cancel₀ _ pr.ne']; exact (Int.fract_lt_one _).le
  have spos : 0 ≤ s := div_nonneg (Int.fract_nonneg _) pr.le
  have eq : θ=(a:ℝ)/p+s := by
    dsimp only [a,s,Int.fract]
    field_simp
    ring
  have point := funext (wave_decompose p θ s a eq)
  rw [point]
  simp_rw [ft_modulated]
  have reindex : (∑ k:ZMod p,‖ft (wave p s) (k-a)‖)=∑ k:ZMod p,‖ft (wave p s) k‖ :=
    (Equiv.subRight (a:ZMod p)).sum_comp (fun k : ZMod p => ‖ft (wave p s) k‖)
  rw [reindex]
  apply (small_mass p s spos sp).trans
  have one : (1:ℝ)≤p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (by linarith [Real.log_nonneg one])


end OrbitSeven.OffGrid
