/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.SymmetricKey.DifferentialTransition
import Mathlib.Tactic.NormNum

/-!
# Difference distribution table and characteristic tests

The small tables below are checked against hand-enumerated XOR fibers. The
round tests use three different boundary widths and both matching and mismatching pairs.
-/

open scoped BigOperators

namespace Cslib.Crypto.SymmetricKey

private def toyBox (x : BitVec 2) : BitVec 1 := if x = 3 then 1 else 0

-- For input difference 00 the four output differences are all 0.
example : differentialTransitionProb toyBox 0 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 0) = 0)).card = 4
    by decide]

example : differentialTransitionProb toyBox 0 1 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 0) = 1)).card = 0
    by decide]

-- For input difference 01, only the last two inputs (10 and 11) give output difference 1.
private theorem fiber_one_one :
    Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 1) = {2, 3} := by decide

private theorem toyBox_one_one : differentialTransitionProb toyBox 1 1 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [fiber_one_one, Finset.card_pair (by decide)]
  norm_num

private theorem toyBox_one_zero : differentialTransitionProb toyBox 1 0 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 0)).card = 2
    by decide]

-- The low-bit projection separates two nonzero rows: 01 always flips the output;
-- 10 never does. This catches a table that gives all nonzero inputs the same row.
private def lowBit (x : BitVec 2) : BitVec 1 := x.setWidth 1

example : differentialTransitionProb lowBit 1 1 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => lowBit x ^^^ lowBit (x ^^^ 1) = 1)).card = 4
    by decide]

example : differentialTransitionProb lowBit 2 1 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  norm_num [show (Finset.univ.filter (fun x => lowBit x ^^^ lowBit (x ^^^ 2) = 1)).card = 0
    by decide]

example : ∑ b, differentialTransitionProb toyBox 1 b = 1 := by
  rw [show (Finset.univ : Finset (BitVec 1)) = {0, 1} by decide, Finset.sum_pair (by decide),
    toyBox_one_zero, toyBox_one_one]
  norm_num

example : Even (Finset.univ.filter (fun x => toyBox x ^^^ toyBox (x ^^^ 1) = 1)).card := by
  rw [fiber_one_one]
  exact ⟨1, by decide⟩

-- XOR-translation by 10 moves the fiber for output difference 1 from {10,11} to {00,01}.
private theorem fiber_one_one_translated :
    Finset.univ.filter (fun x => toyBox (x ^^^ 2) ^^^ toyBox ((x ^^^ 1) ^^^ 2) = 1) = {0, 1} := by
  decide

example : differentialTransitionProb (fun x => toyBox (x ^^^ 2)) 1 1 = 1 / 2 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [fiber_one_one_translated, Finset.card_pair (by decide)]
  norm_num

-- An empty output word is the only possible output difference. An empty input word supplies
-- one input, not zero; the zero row for a constant one-bit output is still concentrated at 0.
example : differentialTransitionProb (fun _ : BitVec 1 => 0#0) 1 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [show ((Finset.univ : Finset (BitVec 1)).filter (fun _ => 0#0 ^^^ 0#0 = 0)).card = 2
    by decide]
  norm_num

example : differentialTransitionProb (fun _ : BitVec 0 => 1#1) 0 0 = 1 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  rw [show ((Finset.univ : Finset (BitVec 0)).filter (fun _ => 1#1 ^^^ 1#1 = 0)).card = 1
    by decide]
  norm_num

private def widths (i : Fin 3) : ℕ := if i = 0 then 2 else if i = 1 then 1 else 3

private def matching : (i : Fin 2) → BitVec (widths i.castSucc) × BitVec (widths i.succ) :=
  Fin.cases (1, 1) (Fin.cases (1, 5) (fun i => i.elim0))

private def mismatching : (i : Fin 2) → BitVec (widths i.castSucc) × BitVec (widths i.succ) :=
  Fin.cases (1, 1) (Fin.cases (0, 5) (fun i => i.elim0))

-- The shared one-bit boundary is 1 in both pairs, even though the endpoints differ in width.
example : IsDifferentialCharacteristic matching :=
  (isDifferentialCharacteristic_iff_adjacent _).2 (by decide)

example : ¬ IsDifferentialCharacteristic mismatching :=
  mt (isDifferentialCharacteristic_iff_adjacent _).1 (by decide)

example : IsDifferentialCharacteristic (w := fun _ => 2) (fun i : Fin 0 => i.elim0) :=
  isDifferentialCharacteristic_zero _

example : IsDifferentialCharacteristic (w := fun _ => 2) (fun _ : Fin 1 => (1, 3)) :=
  (isDifferentialCharacteristic_iff_adjacent _).2 (by decide)

private def rounds : (i : Fin 2) → BitVec (widths i.castSucc) → BitVec (widths i.succ) :=
  Fin.cases toyBox (Fin.cases (fun _ => 0) (fun i => i.elim0))

-- The second round is constant: it cannot realize its prescribed nonzero output difference.
-- This does not invalidate `matching`, a statement about compatibility, not realizability.
example : differentialTransitionProb (rounds 1) (matching 1).1 (matching 1).2 = 0 := by
  apply (differentialTransitionProb_eq_iff _ _ _ _).2
  have h : (Finset.univ.filter (fun x =>
      rounds 1 x ^^^ rounds 1 (x ^^^ (matching 1).1) = (matching 1).2)).card = 0 := by decide
  rw [h]
  simp

-- A client uses translation invariance to read an entry from a translated table.
example : differentialTransitionProb (fun x => toyBox (x ^^^ 3)) 1 0 = 1 / 2 := by
  rw [differentialTransitionProb_xor_input, toyBox_one_zero]

end Cslib.Crypto.SymmetricKey
