import KeyaiFormal.OrbitSeven.OffGridFourierMass

noncomputable section
open Finset Complex KeyaiFormal
namespace OrbitSeven.BlockFourier

variable (d B : ℕ) [NeZero d] [NeZero B]

/-- Repetition of each cyclic sample on B consecutive representatives. -/
def stretch (h : ZMod d → ℂ) (x : ZMod (d*B)) : ℂ := h ((x.val/B:ℕ):ZMod d)

/-- All frequencies in a single residue class modulo d. -/
def frequency (r : ZMod d) (l : ZMod B) : ZMod (d*B) := ((r.val+d*l.val:ℕ):ZMod (d*B))

private def pack (a : ZMod d) (b : ZMod B) : ZMod (d*B) := ((B*a.val+b.val:ℕ):ZMod (d*B))

private theorem pack_val (a : ZMod d) (b : ZMod B) : (pack d B a b).val = B*a.val+b.val := by
  apply ZMod.val_natCast_of_lt
  calc B*a.val+b.val < B*a.val+B := Nat.add_lt_add_left b.val_lt _
       _ = (a.val+1)*B := by ring
       _ ≤ d*B := Nat.mul_le_mul_right _ a.val_lt

private def blockEquiv : ZMod d × ZMod B ≃ ZMod (d*B) where
  toFun z := pack d B z.1 z.2
  invFun x := (((x.val/B:ℕ):ZMod d),((x.val%B:ℕ):ZMod B))
  left_inv := by
    rintro ⟨a,b⟩
    simp [pack_val,Nat.mul_add_div (NeZero.pos B),Nat.div_eq_of_lt b.val_lt,
      Nat.mod_eq_of_lt b.val_lt]
  right_inv := by
    intro x
    have small : x.val/B < d := (Nat.div_lt_iff_lt_mul (NeZero.pos B)).mpr x.val_lt
    simp only [pack,ZMod.val_natCast_of_lt small,
      ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos B)),Nat.div_add_mod,ZMod.natCast_zmod_val]

private theorem kernel (q : ℕ) [NeZero q] (k x : ℕ) :
    ZMod.stdAddChar (-((k:ZMod q)*(x:ZMod q))) =
      exp (-2*(Real.pi:ℂ)*I*k*x/q) := by
  have e := ZMod.stdAddChar_coe (N:=q) (-((k:ℤ)*(x:ℤ)))
  push_cast at e
  rw [e]
  congr 1
  ring

private theorem split_kernel (r a : ZMod d) (l b : ZMod B) :
    ZMod.stdAddChar (-(frequency d B r l * pack d B a b)) =
    ZMod.stdAddChar (-(r*a)) * (OffGrid.wave B (-(r.val:ℝ)/(d*B)) b * ZMod.stdAddChar (-(l*b))) := by
  have e := kernel d r.val a.val
  have f := kernel B l.val b.val
  simp only [ZMod.natCast_zmod_val] at e f
  rw [e,f,frequency,pack,kernel,OffGrid.wave]
  let j : ℤ := -(l.val*a.val:ℕ)
  have period := exp_int_mul_two_pi_mul_I j
  calc
    _ = exp ((j:ℂ)*(2*Real.pi*I)) *
      (exp (-2*(Real.pi:ℂ)*I*r.val*a.val/d) *
       (exp (I*((2*Real.pi*(-(r.val:ℝ)/(d*B))*b.val:ℝ):ℂ)) *
        exp (-2*(Real.pi:ℂ)*I*l.val*b.val/B))) := by
      simp only [←exp_add]
      congr 1
      dsimp only [j]
      push_cast
      have hd : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
      have hb : (B:ℂ)≠0 := by exact_mod_cast NeZero.ne B
      field_simp
      ring
    _ = _ := by rw [period,one_mul]

/-- Exact normalized factorization at frequency r+d*l. There is no
coprimality condition on d and B. The off-grid phase may equal zero. -/
theorem ft_stretch (h : ZMod d → ℂ) (r : ZMod d) (l : ZMod B) :
    ft (stretch d B h) (frequency d B r l) =
      ft h r * ft (OffGrid.wave B (-(r.val:ℝ)/(d*B))) l := by
  simp only [ProofsC44.ft_eq]
  rw [←(blockEquiv d B).sum_comp (fun x => stretch d B h x * ZMod.stdAddChar (-(frequency d B r l*x))),
    Fintype.sum_prod_type]
  change (1:ℂ)/(d*B:ℕ) * (∑ a : ZMod d, ∑ b : ZMod B,
    stretch d B h (pack d B a b)*ZMod.stdAddChar (-(frequency d B r l*pack d B a b))) = _
  have sample (a : ZMod d) (b : ZMod B) : stretch d B h (pack d B a b) = h a := by
    simp [stretch,pack_val,Nat.mul_add_div (NeZero.pos B),Nat.div_eq_of_lt b.val_lt]
  simp_rw [sample,split_kernel,mul_assoc]
  simp_rw [←mul_sum,←mul_assoc]
  rw [←sum_mul]
  push_cast
  ring

/-- Uniform absolute mass in one frequency class. -/
theorem residue_mass (h : ZMod d → ℂ) (r : ZMod d) :
    (∑ l : ZMod B, ‖ft (stretch d B h) (frequency d B r l)‖) ≤
      ‖ft h r‖ * (8*(2+Real.log B)) := by
  simp only [ft_stretch,norm_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (OffGrid.wave_mass B _) (norm_nonneg _)

end OrbitSeven.BlockFourier
