/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Distributed.OperationalTransformation

/-! # Fixtures for the algebraic conditions of operational transformation -/

open Cslib.Distributed.OperationalTransformation

namespace Cslib.Distributed.OperationalTransformationTests

private def addition : System ℕ ℕ where
  step s n := some (s + n)
  concurrent _ _ _ := True
  concurrent_symm _ _ _ h := h

private def untransformed (a _ : ℕ) := a

example : addition.LegalTransformation untransformed := by
  intro _ a _ t _ _
  exact ⟨t + a, rfl⟩

example : addition.C1 untransformed := by
  intro s a b _
  have ha : addition.runFrom s [a, untransformed b a] = some (s + a + b) := rfl
  have hb : addition.runFrom s [b, untransformed a b] = some (s + b + a) := rfl
  exact (addition.c1At_iff_final_states_eq ha hb).2 (Nat.add_right_comm s a b)

example : addition.C2 untransformed := by
  intro _ _ _ _ _
  rfl

-- Equal outputs do not identify histories of different lengths.
example : ¬ addition.Equivalent 0 [] [0] := by
  rintro ⟨hlen, _⟩
  cases hlen

private def distinctAddition : System ℕ ℕ where
  step := addition.step
  concurrent _ a b := a ≠ b
  concurrent_symm _ _ _ h := h.symm

-- Knowing that the first two operations are concurrent is not enough for C2's context.
example : ¬ distinctAddition.TripleContext 0 1 2 1 := by
  intro h
  exact h.2.1.1 rfl

private def partialAddition : System ℕ ℕ where
  step s a := if a = 0 then none else some (s + a)
  concurrent _ _ _ := True
  concurrent_symm _ _ _ h := h

private theorem partialAddition_nonzero {s a : ℕ} (h : partialAddition.LegalFrom s [a]) :
    a ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := h
  change (none : Option ℕ) = some t at ht
  cases ht

-- The context excludes the zero update, so C1 can hold on a partial system.
example : partialAddition.C1 untransformed := by
  intro s a b h
  have ha := partialAddition_nonzero h.2.1
  have hb := partialAddition_nonzero h.2.2
  have h₁ : partialAddition.runFrom s [a, untransformed b a] = some (s + a + b) := by
    simp [System.runFrom, partialAddition, untransformed, ha, hb]
  have h₂ : partialAddition.runFrom s [b, untransformed a b] = some (s + b + a) := by
    simp [System.runFrom, partialAddition, untransformed, ha, hb]
  exact (partialAddition.c1At_iff_final_states_eq h₁ h₂).2 (Nat.add_right_comm s a b)

example : ¬ partialAddition.C1At untransformed 0 0 1 := by
  rintro ⟨_, t, ht, _⟩
  change (none : Option ℕ) = some t at ht
  cases ht

private def bumpEqual (a b : ℕ) : ℕ := if a = b then a + 1 else a

-- Transformations do nothing on a pairwise distinct triple, but C2 need not hold on
-- the nonconcurrent triple (0, 1, 0).
example : distinctAddition.C2 bumpEqual := by
  intro _ a b c h
  have hab : a ≠ b := h.1.1
  have hca : c ≠ a := h.2.1.1
  have hcb : c ≠ b := h.2.2.1
  simp [C2At, bumpEqual, hab, Ne.symm hab, hca, hcb]

example : ¬ C2At bumpEqual 0 1 0 := by
  change ¬ (2 : ℕ) = 1
  decide

private def orderSensitive : System Bool ℕ where
  step s a := match a with
    | 0 => some true
    | 1 => some false
    | _ => if s then some true else none
  concurrent _ a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)
  concurrent_symm _ _ _ := fun
    | Or.inl ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩
    | Or.inr ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩

private def afterLocal : ℕ → ℕ → ℕ
  | 1, 0 => 2
  | _, _ => 0

-- Operation 2 is legal after local operation 0, not after remote operation 1.
example : orderSensitive.LegalTransformation afterLocal := by
  intro _ _ _ t h hstep
  rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨true, rfl⟩
  · have ht : true = t := Option.some.inj hstep
    subst t
    exact ⟨true, rfl⟩

example : ¬ orderSensitive.LegalFrom false [afterLocal 1 0] := by
  rintro ⟨t, ht⟩
  change (none : Option Bool) = some t at ht
  cases ht

private inductive TextOp where
  | insert (position : ℕ) (letter : Char) (priority : ℕ)
  | delete (position : ℕ) (priority : ℕ)
  | idle
  deriving DecidableEq

private def edit : List Char → TextOp → Option (List Char)
  | s, .insert p c _ =>
      if 0 < p ∧ p ≤ s.length + 1 then some (s.take (p - 1) ++ c :: s.drop (p - 1))
      else none
  | s, .delete p _ =>
      if 0 < p ∧ p ≤ s.length then some (s.take (p - 1) ++ s.drop p)
      else none
  | s, .idle => some s

private def text : System (List Char) TextOp where
  step := edit
  concurrent _ _ _ := True
  concurrent_symm _ _ _ h := h

-- The equality guard selects the modification of the insert/delete case discussed in
-- Imine–Rusinowitch–Oster–Molli (2006), §4.1. Only the cases used here are modeled.
private def toyTransform (keepEqual : Bool) : TextOp → TextOp → TextOp
  | .insert p c pr, .delete q _ =>
      if p < q ∨ (keepEqual = true ∧ p = q) then .insert p c pr else .insert (p - 1) c pr
  | .delete p pr, .insert q _ _ =>
      if p < q then .delete p pr else .delete (p + 1) pr
  | .insert p c pr, .insert q d qr =>
      if p < q then .insert p c pr
      else if q < p then .insert (p + 1) c pr
      else if c = d then .idle
      else if qr < pr then .insert (p + 1) c pr else .insert p c pr
  | o, _ => o

private def initial : List Char := ['a', 'b', 'c']
private def insertX : TextOp := .insert 2 'x' 3
private def deleteB : TextOp := .delete 2 2
private def insertY : TextOp := .insert 3 'y' 1
private def badDelete : TextOp := .delete 0 2

-- A shared failure is not history equivalence, even when the lengths agree.
example : ¬ text.Equivalent initial [badDelete] [badDelete] := by
  rintro ⟨_, t, ht, _⟩
  change (none : Option (List Char)) = some t at ht
  cases ht

-- A concurrent but illegal operation is not in the admissible pair context.
example : ¬ text.PairContext initial badDelete insertX := by
  rintro ⟨_, ⟨t, ht⟩, _⟩
  change (none : Option (List Char)) = some t at ht
  cases ht

-- Figure 3 and Example 4.3: the unmodified guard gives axc at the first site and xac
-- at the second. The inserted character moves to position 1, as in Figures 6 and 7.
private theorem c1_fails_on_pair : ¬ text.C1At (toyTransform false) initial insertX deleteB := by
  have h₁ : text.runFrom initial [insertX, toyTransform false deleteB insertX] =
      some ['a', 'x', 'c'] := rfl
  have h₂ : text.runFrom initial [deleteB, toyTransform false insertX deleteB] =
      some ['x', 'a', 'c'] := rfl
  intro h
  have he := (text.c1At_iff_final_states_eq h₁ h₂).1 h
  have hne : (['a', 'x', 'c'] : List Char) ≠ ['x', 'a', 'c'] := by decide
  exact hne he

example : ¬ text.C1 (toyTransform false) := by
  intro h
  exact c1_fails_on_pair (h initial insertX deleteB
    ⟨trivial, ⟨['a', 'x', 'b', 'c'], rfl⟩, ⟨['a', 'c'], rfl⟩⟩)

-- The correction makes that pair converge; this does not assert C1 for all edits.
example : text.C1At (toyTransform true) initial insertX deleteB :=
  ⟨rfl, ['a', 'x', 'c'], rfl, rfl⟩

-- With the old guard, simultaneous edits at position one can transform an insertion
-- into an illegal operation at position zero.
example : ¬ text.LegalTransformation (toyTransform false) := by
  intro h
  obtain ⟨t, ht⟩ := h initial (.insert 1 'x' 3) (.delete 1 2) ['b', 'c']
    ⟨trivial, ⟨['x', 'a', 'b', 'c'], rfl⟩, ⟨['b', 'c'], rfl⟩⟩ rfl
  change (none : Option (List Char)) = some t at ht
  cases ht

-- Example 4.5 and Figures 9 and 10: the two histories first converge to ayc.
example : text.C1At (toyTransform true) initial insertY deleteB :=
  ⟨rfl, ['a', 'y', 'c'], rfl, rfl⟩

private theorem example_context : text.TripleContext initial insertY deleteB insertX :=
  ⟨⟨trivial, ⟨['a', 'b', 'y', 'c'], rfl⟩, ⟨['a', 'c'], rfl⟩⟩,
    ⟨trivial, ⟨['a', 'x', 'b', 'c'], rfl⟩, ⟨['a', 'b', 'y', 'c'], rfl⟩⟩,
    ⟨trivial, ⟨['a', 'x', 'b', 'c'], rfl⟩, ⟨['a', 'c'], rfl⟩⟩⟩

-- The common final state of the first two edits does not determine the transformation of
-- the third. The two histories give different insertion positions, even with the fixed guard.
private theorem c2_fails_on_triple : ¬ C2At (toyTransform true) insertY deleteB insertX := by
  rw [c2At_iff_transformThrough_eq]
  change (.insert 2 'x' 3 : TextOp) ≠ .insert 3 'x' 3
  decide

example : ¬ text.C2 (toyTransform true) := by
  intro h
  exact c2_fails_on_triple (h initial insertY deleteB insertX example_context)

end Cslib.Distributed.OperationalTransformationTests
