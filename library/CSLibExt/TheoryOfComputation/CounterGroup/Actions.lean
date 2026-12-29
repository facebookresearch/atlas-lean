/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.CounterGroup.Model
public import CSLibExt.TheoryOfComputation.CounterGroup.Transfer
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# The slot permutations

A diagonal permutation scales each slot independently. A shear adds a multiple of the second
slot to the first one. Conjugating translations and shears by a diagonal permutation preserves
their respective types.
-/

@[expose] public noncomputable section

namespace CounterGroup.Model

open Function MulAut Polynomial Subgroup Cslib.Decidability
open Equiv (Perm)

/-- Every element of `R` is its own negative: this is `CharTwo.neg_eq` for polynomials over
`ZMod 2`, applied to each coefficient. -/
theorem neg_R (x : R) : -x = x := by
  ext n : 2
  exact CharTwo.neg_eq (x.coeff n)

abbrev Scales := Slot → Rˣ

def diag (w : Scales) : Perms := onSlots {
  toFun := fun v s => ↑(w s) * v s
  invFun := fun v s => ↑(w s)⁻¹ * v s
  left_inv := by intro; ext s : 1; simp [← mul_assoc]
  right_inv := by intro; ext s : 1; simp [← mul_assoc] }

theorem diag_mul (v w : Scales) : diag (v*w) = diag v * diag w := by
  ext ⟨x,k⟩ : 1
  refine Prod.ext ?_ rfl
  funext s
  change ↑(v s * w s) * _ = (v s : R) * (↑(w s) * x s)
  rw [Units.val_mul, mul_assoc]

theorem diag_one : diag 1 = 1 := by
  ext ⟨x,k⟩ : 1
  refine Prod.ext ?_ rfl
  funext s; exact one_mul _

theorem diag_inv (w : Scales) : diag w⁻¹ = (diag w)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← diag_mul, inv_mul_cancel, diag_one]

theorem diag_scale (s : Slot) (a : Rˣ) :
    onSlots (scale s a) = diag (update 1 s a⁻¹) := by
  ext ⟨x,k⟩ : 1
  refine Prod.ext ?_ rfl
  funext j
  change (update x s (↑a⁻¹ * x s)) j = ↑((update (1 : Scales) s a⁻¹) j) * x j
  by_cases e : j = s <;> simp [e]

def move (s : Slot) (a : R) := onSlots (addSlot s a)

def shear (i : ℕ) (a : R) : Perms := onSlots {
  toFun := fun v => update v (i,false) (v (i,false) + a * v (i,true))
  invFun := fun v => update v (i,false) (v (i,false) - a * v (i,true))
  left_inv := by intro; simp
  right_inv := by intro; simp }

@[simp] theorem diag_apply (w : Scales) (x : D) (k : K) :
    diag w (x,k) = (fun s => ↑(w s) * x s, k) := rfl

@[simp] theorem move_apply (s : Slot) (a : R) (x : D) (k : K) :
    move s a (x,k) = (update x s (x s + a), k) := rfl

@[simp] theorem shear_apply (i : ℕ) (a : R) (x : D) (k : K) :
    shear i a (x,k) = (update x (i,false) (x (i,false) + a * x (i,true)), k) := rfl

theorem move_mul (s : Slot) (a b : R) : move s (a+b) = move s a * move s b := by
  ext ⟨x,k⟩ : 1; simp [add_assoc, add_comm a b]

theorem shear_mul (i : ℕ) (a b : R) : shear i (a+b) = shear i a * shear i b := by
  ext ⟨x,k⟩ : 1
  simp [add_mul, add_assoc, add_comm (a * x (i,true)) (b * x (i,true))]

theorem move_inv (s : Slot) (a : R) : (move s a)⁻¹ = move s a := by
  have h : a + a = 0 := by simpa only [neg_R] using neg_add_cancel a
  rw [inv_eq_iff_mul_eq_one, ← move_mul, h]
  ext ⟨x,k⟩ : 1; simp

theorem shear_inv (i : ℕ) (a : R) : (shear i a)⁻¹ = shear i a := by
  rw [inv_eq_iff_mul_eq_one, ← shear_mul, ← neg_R a, neg_R]
  have h : a + a = 0 := by simpa only [neg_R] using neg_add_cancel a
  rw [h]; ext ⟨x,k⟩ : 1; simp

theorem moves (s r : Slot) (a b : R) : Commute (move s a) (move r b) := by
  by_cases h : s = r
  · subst r; rw [Commute, SemiconjBy, ← move_mul, ← move_mul, add_comm]
  rw [Commute, SemiconjBy]
  ext ⟨x,k⟩ : 1
  simp only [Perm.mul_apply, move_apply, update_of_ne h, update_of_ne (Ne.symm h), update_comm h]

theorem shears (i j : ℕ) (a b : R) : Commute (shear i a) (shear j b) := by
  by_cases h : i = j
  · subst j; rw [Commute, SemiconjBy, ← shear_mul, ← shear_mul, add_comm]
  rw [Commute, SemiconjBy]
  ext ⟨x,k⟩ : 1
  have hn : (i,false) ≠ (j,false) := by simp [h]
  simp [h, Ne.symm h, update_comm hn]

theorem diag_move (w : Scales) (s : Slot) (a : R) :
    conj (diag w) (move s a) = move s (↑(w s) * a) := by
  rw [conj_apply, mul_inv_eq_iff_eq_mul]
  ext ⟨x,k⟩ : 1
  simp only [Perm.mul_apply, diag_apply, move_apply, Prod.mk.injEq, and_true]
  funext j; by_cases e : j = s <;> simp [e, mul_add]

theorem diag_shear (w : Scales) (i : ℕ) (a : R) :
    conj (diag w) (shear i a) = shear i (↑(w (i,false)) * a * ↑(w (i,true))⁻¹) := by
  rw [conj_apply, mul_inv_eq_iff_eq_mul]
  ext ⟨x,k⟩ : 1
  simp only [Perm.mul_apply, diag_apply, shear_apply, Prod.mk.injEq, and_true]
  funext j
  by_cases e : j = (i,false)
  · simp [e, mul_add, mul_assoc]
  · simp [e]

theorem shear_move (i k : ℕ) (a : Bool) :
    conj (shear i 1) (move (k,a) (-1)) =
      if i = k ∧ a = true then move (i,false) (-1) * move (i,true) (-1) else move (k,a) (-1) := by
  rw [conj_apply, mul_inv_eq_iff_eq_mul]
  ext ⟨x,c⟩ : 1
  by_cases e : i = k
  · subst k
    cases a
    · simp [add_right_comm]
    · simp [add_assoc, update_comm (show (i,true) ≠ (i,false) by simp)]
  · have hn : (i,false) ≠ (k,a) := by simp [e]
    simp [e, Ne.symm e, update_comm hn]

theorem diag_plus (w : Scales) (f : D → K) :
    conj (diag w) (plus f) = plus (fun v => f (fun s => ↑(w s)⁻¹ * v s)) :=
  onSlots_plus _ _

abbrev Axis (p : List CounterInstr) := {i // i ∈ axes p}

instance instFiniteAxis (p : List CounterInstr) : Finite (Axis p) :=
  (List.finite_toSet (axes p)).to_subtype

def color {p : List CounterInstr} (v : Axis p → Bool) (i : ℕ) :=
  if h : i ∈ axes p then v ⟨i,h⟩ else false

@[simp] theorem color_val {p : List CounterInstr} (v : Axis p → Bool) (i : Axis p) :
    color v i = v i := by simp [color, i.property]

def arg (d : Bool) : P := if d then X else 0

def op (s : Slot) (d e : Bool) :=
  onSlots (scale s (unit (if e then arg d + 1 else arg d)))

def frame (p : List CounterInstr) : Frame (Axis p) (Fin p.length) Perms where
  t i a := op (i,a)
  s i := shear i 1
  b i a := move (i,a) (-1)
  q j v := state (axes p) (color v) (weight p j)

variable {p : List CounterInstr}

theorem shape {g : Perms} (hg : g ∈ (frame p).T) : ∃ w, g = diag w := by
  change g ∈ closure (frame p).tor at hg
  induction hg using closure_induction with
  | mem a ha =>
    obtain ⟨⟨i,b,d,e⟩,rfl⟩ := ha
    exact ⟨_,diag_scale (i.val,b) (unit (if e then arg d + 1 else arg d))⟩
  | one => exact ⟨_,diag_one.symm⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨v,rfl⟩ := ih; obtain ⟨w,rfl⟩ := jh; exact ⟨_,(diag_mul v w).symm⟩
  | inv _ _ ih => obtain ⟨v,rfl⟩ := ih; exact ⟨_,(diag_inv v).symm⟩

theorem abelianT (p : List CounterInstr) : Abelian (frame p).T := by
  intro g hg k hk
  obtain ⟨v,rfl⟩ := shape hg; obtain ⟨w,rfl⟩ := shape hk
  rw [Commute, SemiconjBy, ← diag_mul, ← diag_mul]
  congr 1; funext s; exact Units.ext (mul_comm (v s : R) (w s : R))

private theorem of_fixed {x y : Perms} (h : conj x y = y) : Commute x y :=
  mul_inv_eq_iff_eq_mul.mp h

theorem op_move {s r : Slot} (h : s ≠ r) (d e : Bool) (a : R) :
    Commute (op s d e) (move r a) := by
  apply of_fixed
  rw [op, diag_scale, diag_move, update_of_ne h.symm]; simp

theorem op_shear {i k : ℕ} (h : i ≠ k) (b d e : Bool) :
    Commute (op (i,b) d e) (shear k 1) := by
  apply of_fixed
  rw [op, diag_scale, diag_shear]; simp [h.symm]

theorem both_shear (i : ℕ) (b d e : Bool) :
    Commute (op (i,b) d e * op (i,!b) d e) (shear i 1) := by
  apply of_fixed
  rw [op, op, diag_scale, diag_scale, ← diag_mul, diag_shear]
  cases b <;> simp [-unit_val]

theorem op_state {i : ℕ} {b : Bool} {v : ℕ → Bool} (h : b ≠ v i) (d e : Bool)
    (l : List ℕ) (f : Contents → K) : Commute (op (i,b) d e) (state l v f) := by
  apply of_fixed
  rw [op, state, onSlots_plus]
  congr 1
  funext w
  apply extend_congr
  intro j _
  have hn : (j, v j) ≠ (i,b) := by rintro e; cases e; contradiction
  simp [inputs, scale, hn]

theorem move_state {i : ℕ} {b : Bool} {v : ℕ → Bool} (h : b ≠ v i) (a : R)
    (l : List ℕ) (f : Contents → K) : Commute (move (i,b) a) (state l v f) := by
  apply of_fixed
  rw [move, state, onSlots_plus]
  congr 1
  funext w
  apply extend_congr
  intro j _
  have hn : (j, v j) ≠ (i,b) := by rintro e; cases e; contradiction
  simp [inputs, addSlot, hn]

theorem aligned (i : Axis p) (x : Perms) (c : Bool)
    (h : ∀ d e, Commute (op (i, !c) d e) x) : (frame p).Align (shear i 1) x := by
  apply Frame.align _ (abelianT p)
  rintro _ ⟨⟨k,b,d,e⟩,rfl⟩
  by_cases eq : k = i
  · subst k
    by_cases hb : b = c
    · subst b
      refine ⟨_,mul_mem ((frame p).t_mem i c d e) ((frame p).t_mem i (!c) d e),
        both_shear _ _ _ _,?_⟩
      change conj (op (i,c) d e) x = conj (op (i,c) d e * op (i, !c) d e) x
      rw [map_mul, MulAut.mul_apply, conj_fix (h d e)]
    · have he : b = !c := by cases b <;> cases c <;> simp_all
      subst b
      exact ⟨1,one_mem _,Commute.one_left _,by
        rw [map_one, MulAut.one_apply]; exact conj_fix (h d e)⟩
  · exact ⟨_,(frame p).t_mem k b d e, op_shear (fun he => eq (Subtype.ext he)) b d e, rfl⟩

end CounterGroup.Model
