/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespanUnitPrecedenceParallelBatchingMakespanMemNP

/-!
# Testing NP membership on a two-job chain
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
open MetaMathlibExt.Complexity.NPComplete.UnitPrecedenceParallelBatchingMakespan

private def chain (d : ℕ) : PrecedenceConstrainedSchedulingInstance :=
  ([1, 1], 1, [(0, 1)], d)

private theorem accepts :
    unitPrecedenceParallelBatchingMakespanDec (bitEncode (chain 2)) = true := by
  classical
  simp only [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hp (a b : Task (chain 2)) : Prec (chain 2) a b ↔ a.val = 0 ∧ b.val = 1 := by
    simp [Prec, chain]
  refine ⟨⟨⟨by decide, by decide, by decide, ?_, by decide⟩, by decide⟩,
    Fin.val, ?_, ?_, ?_⟩
  · refine { irrefl := fun a h => ?_, trans := fun a b c h k => ?_ }
    · have := (hp _ _).mp h
      omega
    · have := (hp _ _).mp h
      have := (hp _ _).mp k
      omega
  · intro u
    have h : ∀ t : Task (chain 2), taskLength (chain 2) t = 1 := by decide
    apply Finset.card_le_one.mpr
    simp only [running, Finset.mem_filter, h]
    intro a ha b hb
    apply Fin.ext
    omega
  · decide
  · simp only [hp]
    decide

private theorem rejects :
    unitPrecedenceParallelBatchingMakespanDec (bitEncode (chain 1)) = false := by
  classical
  simp only [unitPrecedenceParallelBatchingMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, σ, -, hd, hp⟩
  let a : Task (chain 1) := ⟨0, by decide⟩
  let b : Task (chain 1) := ⟨1, by decide⟩
  have h : σ a + 1 ≤ σ b := hp a b (by simp [Prec, a, b, chain])
  have k : σ b + 1 ≤ 1 := hd b
  omega

-- The same verifier accepts a bounded witness for deadline two and rejects all
-- bounded witnesses when the deadline is shortened to one.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 2)).length ∧
      v (bitEncode (chain 2), w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 1)).length ∧
      v (bitEncode (chain 1), w) = true := by
  obtain ⟨p, v, hv, h⟩ := unitPrecedenceParallelBatchingMakespan_mem_NP
  exact ⟨p, v, hv, (h _).mp accepts, fun hw => Bool.false_ne_true (rejects.symm.trans
    ((h _).mpr hw))⟩
