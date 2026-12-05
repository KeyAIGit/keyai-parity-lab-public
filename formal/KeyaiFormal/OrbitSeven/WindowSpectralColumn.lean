import KeyaiFormal.OrbitSeven.WindowCellMass
import KeyaiFormal.OrbitSeven.OffGridFourierMass

noncomputable section
namespace OrbitSeven.WindowSpectrum
open Finset KeyaiFormal Complex

def column (p s w : ℕ) [NeZero p] (r : ZMod (2^w)) (x : ZMod p) : ℂ :=
  ZMod.stdAddChar (r*(WindowCells.window s w x.val : ZMod (2^w)))

private theorem char_exp {d : ℕ} [NeZero d] (r : ZMod d) (v : ℕ) :
    ZMod.stdAddChar (r*(v:ZMod d)) =
    exp (I*((2*Real.pi*((r.val:ℝ)/d)*v:ℝ):ℂ)) := by
  have e := ZMod.stdAddChar_coe (N:=d) ((r.val:ℤ)*(v:ℤ))
  push_cast at e ⊢
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  congr 1; ring

private theorem block_phase {p d B : ℕ} [NeZero p] [NeZero d] [NeZero B]
    (r : ZMod d) (x : ZMod p) :
    ZMod.stdAddChar (r*((x.val/B:ℕ):ZMod d)) =
    OffGrid.wave p ((r.val:ℝ)/(d*B)) x * OffGrid.wave B (-(r.val:ℝ)/(d*B)) (x.val:ZMod B) := by
  rw [char_exp]
  unfold OffGrid.wave
  rw [ZMod.val_natCast,←exp_add]
  congr 1
  have h : ((x.val/B:ℕ):ℝ)*B+((x.val%B:ℕ):ℝ)=x.val := by exact_mod_cast Nat.div_add_mod' x.val B
  push_cast
  have hb : (B:ℂ)≠0 := by exact_mod_cast NeZero.ne B
  have hd : (d:ℂ)≠0 := by exact_mod_cast NeZero.ne d
  have eq : ((x.val/B:ℕ):ℂ)*B+((x.val%B:ℕ):ℂ)=x.val := by exact_mod_cast h
  field_simp
  linear_combination (norm := ring) (r.val:ℂ)*eq

private theorem expansion {p d B : ℕ} [NeZero p] [NeZero d] [NeZero B] (r : ZMod d) (x : ZMod p) :
    ZMod.stdAddChar (r*((x.val/B:ℕ):ZMod d)) =
     ∑ l : ZMod B, ft (OffGrid.wave B (-(r.val:ℝ)/(d*B))) l *
       OffGrid.wave p ((r.val:ℝ)/(d*B)+(l.val:ℝ)/B) x := by
  rw [block_phase,ProofsC44.inversion (OffGrid.wave B (-(r.val:ℝ)/(d*B))) (x.val:ZMod B),mul_sum]
  apply sum_congr rfl
  intro l _
  rw [mul_left_comm,char_exp,OffGrid.wave,OffGrid.wave,←exp_add]
  congr 2
  push_cast
  ring

private theorem generic_mass {p d B : ℕ} [NeZero p] [NeZero d] [NeZero B] (r : ZMod d) :
    (∑ k : ZMod p, ‖ft (fun x : ZMod p => ZMod.stdAddChar (r*((x.val/B:ℕ):ZMod d))) k‖) ≤
      (8*(2+Real.log p))*(8*(2+Real.log B)) := by
  let u := OffGrid.wave B (-(r.val:ℝ)/(d*B))
  let v (l : ZMod B) := OffGrid.wave p ((r.val:ℝ)/(d*B)+(l.val:ℝ)/B)
  have transfer (k : ZMod p) :
      ft (fun x : ZMod p => ZMod.stdAddChar (r*((x.val/B:ℕ):ZMod d))) k =
      ∑ l : ZMod B, ft u l*ft (v l) k := by
    rw [ProofsC44.ft_eq]
    simp_rw [expansion (B:=B) r,sum_mul]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [ProofsC44.ft_eq (v l)]
    change _ * (∑ x : ZMod p, (ft u l * v l x) * _) = _
    simp_rw [mul_assoc (ft u l)]
    rw [←mul_sum]
    ring
  simp_rw [transfer]
  calc
    _ ≤ ∑ k : ZMod p, ∑ l : ZMod B, ‖ft u l‖ * ‖ft (v l) k‖ :=
      sum_le_sum (fun k _ => (norm_sum_le _ _).trans_eq (by simp only [norm_mul]))
    _ = ∑ l : ZMod B, ‖ft u l‖ * ∑ k : ZMod p, ‖ft (v l) k‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ l : ZMod B, ‖ft u l‖ * (8*(2+Real.log p)) :=
      sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (OffGrid.wave_mass p _) (norm_nonneg _))
    _ = (8*(2+Real.log p)) * ∑ l : ZMod B, ‖ft u l‖ := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (OffGrid.wave_mass B _) (by positivity)

/-- Total spectral cost of a single quotient character evaluated on
canonical window values. At offset zero there is no block-stretch cost. -/
theorem column_mass (p s w : ℕ) [NeZero p] (r : ZMod (2^w)) :
    (∑ k : ZMod p, ‖ft (column p s w r) k‖) ≤
      (8*(2+Real.log p))*(if s=0 then 1 else 8*(2+Real.log (2^s:ℕ))) := by
  by_cases h : s=0
  · subst s
    have e : column p 0 w r=OffGrid.wave p ((r.val:ℝ)/(2^w:ℕ)) := by
      funext x
      simp only [column,WindowCells.window,pow_zero,Nat.div_one,ZMod.natCast_mod]
      exact char_exp r x.val
    simpa [e] using (OffGrid.wave_mass p ((r.val:ℝ)/(2^w:ℕ)))
  · rw [if_neg h]
    have e : column p s w r = fun x : ZMod p => ZMod.stdAddChar (r*((x.val/(2^s):ℕ):ZMod (2^w))) := by
      funext x
      simp only [column,WindowCells.window,ZMod.natCast_mod]
    rw [e]
    exact generic_mass r

end OrbitSeven.WindowSpectrum
