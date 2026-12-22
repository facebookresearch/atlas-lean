/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.LabelledSequences
import Mathlib.Tactic.NormNum

/-! # Small labelled-sequence counts -/

namespace MathlibExt.LabelledClass

private def withNulls : LabelledClass where
  obj
    | 0 => Bool
    | 1 => Unit
    | _ + 2 => Empty
  fintypeObj n := by cases n with
    | zero => infer_instance
    | succ n => cases n <;> infer_instance

private theorem null_zero : withNulls.count 0 = 2 := by decide
private theorem null_one : withNulls.count 1 = 1 := by decide

-- Length zero is the one empty list, not a choice of null objects from the base class.
example : (withNulls.fixedLength 0).count 0 = 1 ∧ (withNulls.fixedLength 0).count 1 = 0 := by
  simp [fixedLength, count_emptySequence]

-- Three empty-label entries can each independently hold either of the two null objects.
example : PowerSeries.constantCoeff ((withNulls.fixedLength 3).egf) = 8 := by
  rw [egf_fixedLength, map_pow, constantCoeff_egf, null_zero]
  norm_num

private theorem null_seq_one : (withNulls.fixedLength 3).count 1 = 12 := by
  norm_num [fixedLength, count_prod, Finset.sum_range_succ, count_emptySequence,
    null_zero, null_one]

-- One atom has three ordered positions, and there are two choices for each of the other slots.
example : (withNulls.fixedLength 3).count 1 = 12 ∧
    PowerSeries.coeff 1 (withNulls.egf ^ 3) = 12 := by
  refine ⟨null_seq_one, ?_⟩
  have h := factorial_mul_coeff_egf (withNulls.fixedLength 3) 1
  rw [null_seq_one, egf_fixedLength] at h
  simpa using h

private def atom : LabelledClass where
  obj
    | 0 => Empty
    | 1 => Unit
    | _ + 2 => Empty
  fintypeObj n := by cases n with
    | zero => infer_instance
    | succ n => cases n <;> infer_instance

private theorem atom_zero : atom.count 0 = 0 := by decide
private theorem atom_one : atom.count 1 = 1 := by decide
private theorem atom_two : atom.count 2 = 0 := by decide

-- Two differently labelled atoms occur in both orders, so the count is 2, not 1.
example : (atom.fixedLength 2).count 2 = 2 := by
  norm_num [fixedLength, count_prod, Finset.sum_range_succ, count_emptySequence, atom_zero,
    atom_one, atom_two]

private theorem atom_no_null : IsEmpty (atom.obj 0) := ⟨fun x => Empty.elim x⟩

-- Unrestricted sequences use the positive-size assumption only for finiteness of the union.
example (x : (atom.sequences atom_no_null).obj 1) : x.1 ≤ 1 :=
  atom.length_le_size atom_no_null x.2

end MathlibExt.LabelledClass
