/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.NielsenLengths.Positivity
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-!
# Short words on two triples with prescribed overlaps

Number the two base words by slots zero and one. For a nonempty overlap
of two triples, the next 26 slots use the inverse first word followed by
a relabeled second word. The three base-three digits describe the matching
indices. Every projection of the resulting family can be expressed by a
short list of integer coefficients on these slots.
-/

@[expose] public section

namespace MathlibExt.NielsenLengths

/-- A real function on automorphisms of a free group on five letters. -/
abbrev Cost := MulAut (FreeGroup (Fin 5)) → ℝ

/-- Real length assigned by `D` to the evaluation of a word. -/
noncomputable def cost (D : Cost) (w : Odd.Word) := D (evaluate w)

namespace Alignments

/-- Ternary digit for an overlap, in unrelated, equal, opposite order. -/
def digit : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

/-- Read the low ternary digit as an overlap. -/
def read (n : ℕ) : Option Bool :=
  if n % 3 = 0 then none else some (decide (n % 3 = 1))

/-- Pack the three overlaps, starting at the low digit. -/
def number (i j k : Option Bool) := digit i + 3 * digit j + 9 * digit k

/-- Position and sign of the second copy of `a` in alignment `n`. For the
first three labels, when at least one is matched, assign unmatched labels
to 3 and 4 in order. In general a nonzero digit keeps the label with the
encoded sign. A zero digit selects 4 if an earlier label among 0 and 1
also has digit zero, and 3 otherwise. -/
def place (n : ℕ) (a : Fin 5) : Fin 5 × Bool :=
  match read (n / 3^a.val) with
  | some s => (a,s)
  | none =>
    if (a.val ≥ 1 ∧ read n = none) ∨ (a.val ≥ 2 ∧ read (n/3) = none)
    then (4,true) else (3,true)

/-- Apply the indicated alignment to a signed letter, reversing its sign
when the overlap is opposite. -/
def placed (n : ℕ) (x : Fin 5 × Bool) : Fin 5 × Bool :=
  let p := place n x.1
  (p.1, if p.2 then x.2 else !x.2)

/-- Reverse the list and invert the moves by changing the second signs. -/
def backwards (u : Odd.Word) : Odd.Word :=
  u.reverse.map fun (a,b) => (a,b.1,!b.2)

/-- Slots 0 and 1 hold the base words. Slot `n+2` spells the inverse of the
first followed by a copy of the second aligned by the digits of `n+1`. -/
def word (xy : ℕ × ℕ) : ℕ → Odd.Word
  | 0 => Odd.baseWord xy.1
  | 1 => Odd.baseWord xy.2
  | n+2 => backwards (Odd.baseWord xy.1) ++
    (Odd.baseWord xy.2).map fun (x,y) => (placed (n+1) x, placed (n+1) y)

/-- The Gram expression at every nonempty overlap. For the empty overlap
use zero. The inputs are codes of the two base words. -/
noncomputable def family (D : Cost) : Family ℕ := fun i j k xy =>
  let n := number i j k
  if n = 0 then 0 else cost D (word xy 0) + cost D (word xy 1) - cost D (word xy (n+1))

/-- Multiply a list of coefficients by a common integer. -/
def scale {X : Type} (c : ℤ) (t : List (ℤ × X)) := t.map fun a => (c*a.1,a.2)

/-- Evaluation commutes with multiplying every coefficient by the same integer. -/
theorem scale_value {X : Type} (f : X → ℝ) (c : ℤ) (t : List (ℤ × X)) :
    value f (scale c t) = c * value f t := by
  simp only [value, scale, List.map_map, Function.comp_def, Int.cast_mul, mul_assoc,
    List.sum_map_mul_left]

/-- Substitute integer combinations `g` for the keys of a list. -/
def substTerms {X Y : Type} (g : X → List (ℤ × Y)) (t : List (ℤ × X)) :=
  t.flatMap fun a => scale a.1 (g a.2)

/-- Evaluation after substitution agrees with evaluation at the substituted values. -/
theorem subst_value {X Y : Type} (f : Y → ℝ) (g : X → List (ℤ × Y)) (t : List (ℤ × X)) :
    value f (substTerms g t) = value (fun i => value f (g i)) t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have plus (u v : List (ℤ × Y)) : value f (u ++ v) = value f u + value f v := by
      simp [value]
    rw [show substTerms g (a :: t) = scale a.1 (g a.2) ++ substTerms g t from rfl,
      plus, scale_value, ih]
    rfl

/-- The three slots and coefficients of a nonempty Gram expression,
or the empty list for the empty overlap. -/
def gram (n : ℕ) : List (ℤ × ℕ) :=
  if n = 0 then [] else [(1,0), (1,1), (-1,n+1)]

/-- Expand three successive projections in the slots of a word pair. -/
def packet (a b c : Part) : List (ℤ × ℕ) :=
  collect (substTerms (fun k => substTerms (fun j => substTerms
    (fun i => gram (number i j k)) a.terms) b.terms) c.terms)

private theorem gram_value (D : Cost) (xy : ℕ × ℕ) (i j k : Option Bool) :
    value (cost D ∘ word xy) (gram (number i j k)) = family D i j k xy := by
  simp only [gram, family]
  split <;> simp [value, sub_eq_add_neg, add_assoc]

/-- Evaluating the expanded coefficients at the words of a pair gives the
entry of the projected kernel for that pair and any three parts. -/
theorem packet_value (D : Cost) (xy : ℕ × ℕ) (a b c : Part) :
    value (cost D ∘ word xy) (packet a b c) = block (family D) a b c xy := by
  simp only [packet, collect_value, subst_value, gram_value]
  rfl

end Alignments

end MathlibExt.NielsenLengths
