/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
import Mathlib.Tactic.IntervalCases

/-! # Catalan specialization and the first nontrivial recovery condition -/

open MetaMathlibExt DyckStep

-- At k=0 there is no padding, every nonempty Dyck word ends in D, and no prefix
-- can have negative height. This gives the classical count in Carvalho et al., Remark 7, p. 13.
example {n : ℕ} (hn : 1 ≤ n) : ascendingNaplesCount n 0 = catalan n := by
  classical
  rw [ascendingNaplesCount_eq_card_dyckPath hn, Finset.filter_true_of_mem, Finset.card_univ]
  · exact DyckWord.card_dyckWord_semilength_eq_catalan n
  · intro w _
    have len := w.val.two_mul_semilength_eq_length
    have hne : w.val.toList ≠ [] := by
      intro he; rw [he, List.length_nil, w.property] at len; omega
    refine ⟨by simp, ?_, ?_⟩
    · have he := List.dropLast_append_getLast hne
      rw [w.val.getLast_eq_D] at he
      exact ⟨w.val.toList.dropLast, he⟩
    · intro i _ _ hneg; rw [dyckStepHeight_eq] at hneg
      have := w.val.count_D_le_count_U (i + 1); omega

private abbrev base (w : DyckWord) := [U] <+: w.toList ∧ [D, D] <:+ w.toList
private abbrev recovers (w : DyckWord) :=
  ∀ i, i + 2 < 8 → w.toList[i]? = some D → dyckStepHeight w.toList (i + 1) < 1 →
    ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 ∧ j ≤ 8 ∧ (1 : ℤ) < dyckStepHeight w.toList j

-- At n=3,k=1 the padding constraints alone give nine paths, but only eight recover.
open Classical in
example : (Finset.univ.filter (fun p : {w : DyckWord // w.semilength = 4} ↦ base p.val)).card = 9 ∧
    (Finset.univ.filter (fun p : {w : DyckWord // w.semilength = 4} ↦
      base p.val ∧ recovers p.val)).card = 8 := by
  constructor
  · have e := descendingNaplesCount_eq_card_dyckPath (n := 3) (k := 1) (by decide) (by decide)
    simpa [base] using e.symm.trans (by decide : descendingNaplesCount 3 1 = 9)
  · have eqn := ascendingNaplesCount_eq_card_dyckPath (n := 3) (k := 1) (by decide)
    convert (eqn.symm.trans (by decide : ascendingNaplesCount 3 1 = 8)) using 2
    ext p; simp [base, recovers, and_assoc]

-- The excluded word is UD UD UUDD: after its first D the next two heights are 1 and 0.
example : let w := (0 : DyckWord).nest + (0 : DyckWord).nest + (0 : DyckWord).nest.nest
    base w ∧ ¬ recovers w := by
  intro w
  refine ⟨by decide, fun h ↦ ?_⟩
  obtain ⟨j, hj, htime, _, hpos⟩ := h 1 (by decide) rfl (by decide)
  interval_cases j <;> revert hpos <;> decide
