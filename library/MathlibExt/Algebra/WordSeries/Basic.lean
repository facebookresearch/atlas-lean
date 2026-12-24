/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.List.TakeDrop

/-!
# Binary series on words with restricted transitions

Each letter carries a block and a label. Only adjacent left-right pairs are restricted.
At an unpaired letter, the four coefficients obtained by varying the label sum to zero.
Multiplication is convolution over cuts of an allowed word.
-/

@[expose] public noncomputable section

namespace WordSeries

abbrev Bit := ZMod 2
abbrev Idx := Fin 4

inductive Block where
  | left (i : Idx)
  | right (j : Idx)
  deriving DecidableEq

open Block

abbrev Letter := Block × Idx
abbrev Word := List Letter

-- The cycle with rows 1100, 0110, 0011, 1001, and a switch of two of its edges.
def cycle (r t : Idx) : Bit := if t = r ∨ t = r + 1 then 1 else 0

def rowBit (r : Idx) : Bit := if r = 0 ∨ r = 2 then 1 else 0

def colBit (t : Idx) : Bit := if t = 0 ∨ t = 3 then 1 else 0

def allows (diag : Bool) (r t : Idx) : Prop :=
  cycle r t = if diag then rowBit r * colBit t else 0

instance instDecidableAllows (diag : Bool) (r t : Idx) : Decidable (allows diag r t) :=
  inferInstanceAs (Decidable (_ = (_ : Bit)))

def adjacent : Letter → Letter → Prop
  | (left i, r), (right j, t) => allows (decide (i = j)) r t
  | _, _ => True

abbrev Valid (w : Word) := w.IsChain adjacent

/-- Binary coefficients supported on valid words, with even parity at each position where
all four labels are allowed. -/
@[ext] structure Series where
  coeff : Word → Bit
  support : ∀ w, ¬ Valid w → coeff w = 0
  parity : ∀ (p : Word) (b : Block) (s : Word), (∀ t, Valid (p ++ (b, t) :: s)) →
    ∑ t, coeff (p ++ (b, t) :: s) = 0

namespace Series

open Finset

instance instZero : Zero Series := ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance instOne : One Series := ⟨⟨fun w => if w = [] then 1 else 0, by
  intro w h
  have : w ≠ [] := by rintro rfl; exact h .nil
  simp [this], by simp⟩⟩

instance instAdd : Add Series := ⟨fun a b => ⟨fun w => a.coeff w + b.coeff w,
  fun w h => by rw [a.support w h, b.support w h, add_zero],
  fun p i s h => by rw [sum_add_distrib, a.parity p i s h, b.parity p i s h, add_zero]⟩⟩

instance instNeg : Neg Series := ⟨fun a => ⟨fun w => -a.coeff w,
  fun w h => by rw [a.support w h, neg_zero],
  fun p i s h => by rw [sum_neg_distrib, a.parity p i s h, neg_zero]⟩⟩

def conv (f g : Word → Bit) (w : Word) : Bit :=
  ∑ k ∈ range (w.length + 1), f (w.take k) * g (w.drop k)

private theorem conv_cons (f g : Word → Bit) (x : Letter) (w : Word) :
    conv f g (x :: w) = f [] * g (x :: w) + conv (fun v => f (x :: v)) g w := by
  rw [conv, List.length_cons, sum_range_succ', add_comm]
  simp only [conv, List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]

private theorem conv_assoc (f g h : Word → Bit) (w : Word) :
    conv (conv f g) h w = conv f (conv g h) w := by
  induction w generalizing f with
  | nil => simp [conv, mul_assoc]
  | cons x w ih =>
    rw [conv_cons, conv_cons f (conv g h), conv_cons g h, mul_add, ← ih]
    have he : conv f g [] = f [] * g [] := by simp [conv]
    rw [he, mul_assoc, add_assoc]
    congr 1
    simp only [conv, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    change conv f g (x :: w.take k) * _ = _
    rw [conv_cons, add_mul, mul_assoc]
    rfl

private theorem parity_conv (a b : Series) (p : Word) (i : Block) (s : Word)
    (h : ∀ t, Valid (p ++ (i, t) :: s)) :
    ∑ t, conv a.coeff b.coeff (p ++ (i, t) :: s) = 0 := by
  simp only [conv, List.length_append, List.length_cons]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ p.length
  · simp only [List.take_append_of_le_length hk, List.drop_append_of_le_length hk]
    rw [← mul_sum, b.parity, mul_zero]
    intro t
    have e := h t
    rw [← List.take_append_drop k p, List.append_assoc] at e
    exact e.right_of_append
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show p.length + 1 ≤ k by omega)
    simp only [Nat.add_assoc, Nat.add_comm 1 n, List.take_append, List.drop_append,
      List.take_of_length_le (by omega : p.length ≤ p.length + (n + 1)),
      Nat.add_sub_cancel_left, List.take_succ_cons, List.drop_succ_cons]
    rw [← sum_mul, a.parity, zero_mul]
    intro t
    have e := h t
    rw [← List.take_append_drop n s, ← List.cons_append, ← List.append_assoc] at e
    exact e.left_of_append

open Classical in
instance instMul : Mul Series := ⟨fun a b =>
  ⟨fun w => if Valid w then conv a.coeff b.coeff w else 0,
    fun _ h => ite_eq_right h, fun p i s h => by
      simp only [ite_eq_left (h _)]
      exact parity_conv a b p i s h⟩⟩

@[simp] theorem zero_coeff (w : Word) : (0 : Series).coeff w = 0 := rfl

@[simp] theorem one_coeff (w : Word) : (1 : Series).coeff w = if w = [] then 1 else 0 := rfl

@[simp] theorem add_coeff (a b : Series) (w : Word) :
    (a + b).coeff w = a.coeff w + b.coeff w := rfl

@[simp] theorem neg_coeff (a : Series) (w : Word) : (-a).coeff w = -a.coeff w := rfl

theorem mul_coeff (a b : Series) {w : Word} (hw : Valid w) :
    (a * b).coeff w = conv a.coeff b.coeff w := ite_eq_left hw

theorem ext_valid {a b : Series} (h : ∀ w, Valid w → a.coeff w = b.coeff w) : a = b := by
  ext w
  by_cases hw : Valid w
  · exact h w hw
  · rw [a.support w hw, b.support w hw]

theorem assoc (a b c : Series) : a * b * c = a * (b * c) := by
  apply ext_valid
  intro w hw
  rw [mul_coeff _ _ hw, mul_coeff _ _ hw]
  refine Eq.trans ?_ ((conv_assoc a.coeff b.coeff c.coeff w).trans ?_)
  · apply sum_congr rfl
    intro k _
    have h := hw
    rw [← List.take_append_drop k w] at h
    rw [mul_coeff _ _ h.left_of_append]
  · apply sum_congr rfl
    intro k _
    have h := hw
    rw [← List.take_append_drop k w] at h
    rw [mul_coeff _ _ h.right_of_append]

instance instRing : Ring Series := Ring.ofMinimalAxioms
  (fun a b c => by ext; simp [add_assoc]) (fun a => by ext; simp)
  (fun a => by ext; simp only [add_coeff, neg_coeff, neg_add_cancel, zero_coeff]) assoc
  (fun a => by
    apply ext_valid
    intro w hw
    rw [mul_coeff _ _ hw, conv, sum_eq_single 0]
    · simp
    · intro k hk hn
      have : w.take k ≠ [] := by
        intro h
        have e := congrArg List.length h
        simp only [List.length_take, List.length_nil] at e
        simp only [mem_range] at hk
        omega
      simp [this]
    · simp)
  (fun a => by
    apply ext_valid
    intro w hw
    rw [mul_coeff _ _ hw, conv, sum_eq_single w.length]
    · simp
    · intro k hk hn
      have : w.drop k ≠ [] := by
        intro h
        have e := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at e
        simp only [mem_range] at hk
        omega
      simp [this]
    · simp)
  (fun a b c => by
    apply ext_valid
    intro w hw
    simp only [add_coeff, mul_coeff _ _ hw, conv, mul_add, sum_add_distrib])
  (fun a b c => by
    apply ext_valid
    intro w hw
    simp only [add_coeff, mul_coeff _ _ hw, conv, add_mul, sum_add_distrib])

@[simp] theorem sub_coeff (a b : Series) (w : Word) :
    (a - b).coeff w = a.coeff w - b.coeff w := by simp [sub_eq_add_neg]

instance instNontrivial : Nontrivial Series :=
  ⟨0, 1, fun h => by simpa using congrArg (fun a : Series => a.coeff []) h⟩

end Series
end WordSeries
