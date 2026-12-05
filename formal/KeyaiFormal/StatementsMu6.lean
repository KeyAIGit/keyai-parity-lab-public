import Mathlib

/-! Lower bounds for an abstract group model with equality up to roots of unity. -/

namespace KeyaiFormal

open Finset

@[ext]
structure GForm (n : ℕ) where

  a : ZMod n

  b : ZMod n

def GForm.eval {n : ℕ} (f : GForm n) (x : ZMod n) : ZMod n := f.a + f.b * x

def GForm.scale {n : ℕ} (u : ZMod n) (f : GForm n) : GForm n := ⟨u * f.a, u * f.b⟩

def GForm.gen (n : ℕ) : GForm n := ⟨1, 0⟩

def GForm.chal (n : ℕ) : GForm n := ⟨0, 1⟩

def wView {n : ℕ} (W : Subgroup (ZMod n)ˣ) (L : List (GForm n)) (x : ZMod n) :
    Set (ℕ × ℕ × (ZMod n)ˣ) :=
  {r | ∃ f g : GForm n, L[r.1]? = some f ∧ L[r.2.1]? = some g ∧ r.2.2 ∈ W ∧
    f.eval x = (r.2.2 : ZMod n) * g.eval x}

structure WGenericAlg (n : ℕ) (α : Type) where

  next : Set (ℕ × ℕ × (ZMod n)ˣ) → GForm n

  out : Set (ℕ × ℕ × (ZMod n)ˣ) → α

def WGenericAlg.held {n : ℕ} {α : Type} (A : WGenericAlg n α) (W : Subgroup (ZMod n)ˣ)
    (x : ZMod n) : ℕ → List (GForm n)
  | 0 => [GForm.gen n, GForm.chal n]
  | k + 1 => WGenericAlg.held A W x k ++ [A.next (wView W (WGenericAlg.held A W x k) x)]

def WGenericAlg.run {n : ℕ} {α : Type} (A : WGenericAlg n α) (W : Subgroup (ZMod n)ˣ)
    (q : ℕ) (x : ZMod n) : α :=
  A.out (wView W (A.held W x q) x)

def GForm.elem {A : Type*} [AddCommGroup A] {n : ℕ} (G H : A) (f : GForm n) : A :=
  f.a.val • G + f.b.val • H

def wGroupView {A : Type*} [AddCommGroup A] {n : ℕ} (G : A) (W : Subgroup (ZMod n)ˣ)
    (L : List (GForm n)) (x : ZMod n) : Set (ℕ × ℕ × (ZMod n)ˣ) :=
  {r | ∃ f g : GForm n, L[r.1]? = some f ∧ L[r.2.1]? = some g ∧ r.2.2 ∈ W ∧
    f.elem G (x.val • G) = (r.2.2 : ZMod n).val • g.elem G (x.val • G)}

open Classical in

noncomputable def wBadSet {n : ℕ} [NeZero n] (W : Subgroup (ZMod n)ˣ) {m : ℕ}
    (F : Fin m → GForm n) : Finset (ZMod n) :=
  univ.filter (fun x => ∃ i j : Fin m, ∃ w ∈ W,
    (F i).eval x = (w : ZMod n) * (F j).eval x ∧ F i ≠ GForm.scale (w : ZMod n) (F j))

abbrev mu6 (n : ℕ) : Subgroup (ZMod n)ˣ := rootsOfUnity 6 (ZMod n)

open Classical in

noncomputable def wSuccessCount {n : ℕ} [NeZero n] (W : Subgroup (ZMod n)ˣ) {α Ω : Type}
    [Fintype Ω] (A : Ω → WGenericAlg n α) (q : ℕ) (T : ZMod n → α) : ℕ :=
  (univ.filter (fun p : Ω × ZMod n => (A p.1).run W q p.2 = T p.2)).card

noncomputable def wSuccessProb {n : ℕ} [NeZero n] (W : Subgroup (ZMod n)ˣ) {α Ω : Type}
    [Fintype Ω] (A : Ω → WGenericAlg n α) (q : ℕ) (T : ZMod n → α) : ℝ :=
  (wSuccessCount W A q T : ℝ) / ((Fintype.card Ω : ℝ) * (n : ℝ))

def WViewGroup : Prop :=
  ∀ (A : Type) [AddCommGroup A] (n : ℕ) [NeZero n] (G : A), addOrderOf G = n →
    ∀ (W : Subgroup (ZMod n)ˣ) (L : List (GForm n)) (x : ZMod n),
      wGroupView G W L x = wView W L x

def WBadSetCard : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (W : Subgroup (ZMod n)ˣ) (m : ℕ) (F : Fin m → GForm n),
    (wBadSet W F).card ≤ Nat.card W * m.choose 2 + m

def WGenericConstant : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (W : Subgroup (ZMod n)ˣ) (α : Type)
    (A : WGenericAlg n α) (q : ℕ),
    ∃ (c : α) (B : Finset (ZMod n)), B.card ≤ Nat.card W * (q + 2).choose 2 + (q + 2) ∧
      ∀ x : ZMod n, x ∉ B → A.run W q x = c

open Classical in

def WGenericAgreement : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (W : Subgroup (ZMod n)ˣ) (α : Type)
    (A : WGenericAlg n α) (q : ℕ) (T : ZMod n → α) (M : ℕ),
    (∀ a : α, (univ.filter (fun x : ZMod n => T x = a)).card ≤ M) →
      (univ.filter (fun x : ZMod n => A.run W q x = T x)).card ≤
        M + (Nat.card W * (q + 2).choose 2 + (q + 2))

def Mu6Card : Prop :=
  ∀ (n : ℕ) [Fact n.Prime], 6 ∣ n - 1 → Nat.card (mu6 n) = 6

def Mu6Eq : Prop :=
  ∀ (n : ℕ) [Fact n.Prime] (lam : ZMod n), lam ^ 2 + lam + 1 = 0 →
    ∀ u : (ZMod n)ˣ, u ∈ mu6 n ↔
      (u : ZMod n) ∈ ({1, -1, lam, -lam, lam ^ 2, -lam ^ 2} : Finset (ZMod n))

def Mu6PredicateProb : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (Ω : Type) [Fintype Ω] (A : Ω → WGenericAlg n Bool)
    (q : ℕ) (T : ZMod n → Bool),
    wSuccessProb (mu6 n) A q T ≤
      max (((univ.filter (fun x : ZMod n => T x = true)).card : ℝ) / (n : ℝ))
          (1 - ((univ.filter (fun x : ZMod n => T x = true)).card : ℝ) / (n : ℝ)) +
        ((6 * (q + 2).choose 2 + (q + 2) : ℕ) : ℝ) / (n : ℝ)

def Mu6DlogProb : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (Ω : Type) [Fintype Ω]
    (A : Ω → WGenericAlg n (ZMod n)) (q : ℕ),
    wSuccessProb (mu6 n) A q id ≤ ((6 * (q + 2).choose 2 + (q + 2) + 1 : ℕ) : ℝ) / (n : ℝ)

def Mu6DlogSqrt : Prop :=
  ∀ (n : ℕ) [NeZero n] [Fact n.Prime] (Ω : Type) [Fintype Ω]
    (A : Ω → WGenericAlg n (ZMod n)) (q : ℕ) (ε : ℝ),
    ε ≤ wSuccessProb (mu6 n) A q id →
      Real.sqrt (2 * ε) * Real.sqrt ((n : ℝ) / 6) ≤ (q : ℝ) + 2

end KeyaiFormal
