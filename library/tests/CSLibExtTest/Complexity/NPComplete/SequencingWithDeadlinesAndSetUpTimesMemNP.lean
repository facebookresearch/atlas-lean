/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesMemNP
import Mathlib.Tactic.FinCases

/-!
# SEQUENCING WITH DEADLINES AND SET-UP TIMES NP membership tests

For every set-up time `s` of the second compiler, the tests decide an instance with two short
tasks of the first compiler, due early, and one task of the second compiler: it is a yes-instance
exactly when `s ≤ 3`. NP membership then puts the complement of the decision problem in coNP.
-/

namespace CSLibExtTest.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimes

-- Compiler `0` needs no set-up and compiler `1` needs `s`; tasks `0` and `1` of compiler `0` take
-- one unit each and are due at `2`, and task `2` of compiler `1` takes two units and is due at `7`.
private abbrev grouped (s : ℕ) : SequencingWithDeadlinesAndSetUpTimesInstance :=
  ([0, s], [(1, 2, 0), (1, 2, 0), (2, 7, 1)])

-- Tasks `0` and `1` fill `[0, 2)`, so task `2` runs last, directly after one of them, and cannot
-- start before `2 + s`; it is due at `7`. Starting task `2` at `5` works for every `s ≤ 3`.
example (s : ℕ) :
    sequencingWithDeadlinesAndSetUpTimesDec (bitEncode (grouped s)) = true ↔ s ≤ 3 := by
  simp only [sequencingWithDeadlinesAndSetUpTimesDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, σ, ⟨hi, ho⟩, hd, hs⟩
    have h₀ : σ 0 + 1 ≤ 2 := hd 0
    have h₁ : σ 1 + 1 ≤ 2 := hd 1
    have h₂ : σ 2 + 2 ≤ 7 := hd 2
    have hne (a b : Task (grouped s)) (hab : (a : ℕ) ≠ b) : σ a ≠ σ b :=
      fun e => hab (congrArg Fin.val (hi e))
    have h01 : σ 0 ≠ σ 1 := hne 0 1 (by simp)
    -- Task `2` cannot run before task `0` or task `1`.
    have l0 : σ 0 < σ 2 := by
      by_contra h
      have : σ 2 + 2 ≤ σ 0 := ho 0 2 (lt_of_le_of_ne (not_lt.mp h) (hne 2 0 (by simp)))
      omega
    have l1 : σ 1 < σ 2 := by
      by_contra h
      have : σ 2 + 2 ≤ σ 1 := ho 1 2 (lt_of_le_of_ne (not_lt.mp h) (hne 2 1 (by simp)))
      omega
    -- The later of tasks `0` and `1` starts at `1` and directly precedes task `2`.
    rcases Nat.lt_or_gt_of_ne h01 with h | h
    · have := hs 1 2 l1 (fun t'' ⟨a, b⟩ => by fin_cases t'' <;> simp at a b; omega)
        (by simp [compiler])
      change σ 1 + 1 + s ≤ σ 2 at this
      omega
    · have := hs 0 2 l0 (fun t'' ⟨a, b⟩ => by fin_cases t'' <;> simp at a b; omega)
        (by simp [compiler])
      change σ 0 + 1 + s ≤ σ 2 at this
      omega
  · intro hs
    refine ⟨fun x hx => ?_, fun t => if (t : ℕ) = 2 then 5 else t, ⟨fun a b h => ?_,
      fun t t' h => ?_⟩, fun t => ?_, fun t t' h _ hk => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp
    · fin_cases a <;> fin_cases b <;> simp_all
    · fin_cases t <;> fin_cases t' <;> simp_all [taskLength]
    · fin_cases t <;> simp [taskLength, deadline]
    · fin_cases t <;> fin_cases t' <;> simp_all [taskLength, compiler, setUpTime] <;> omega

-- The complement of the decision problem belongs to coNP.
example : (sequencingWithDeadlinesAndSetUpTimesDec)ᶜ ∈ MetaMathlibExt.ComplexityTheory.coNP := by
  simpa [MetaMathlibExt.ComplexityTheory.coNP] using sequencingWithDeadlinesAndSetUpTimes_mem_NP

end CSLibExtTest.Complexity.NPComplete.SequencingWithDeadlinesAndSetUpTimesMemNP
