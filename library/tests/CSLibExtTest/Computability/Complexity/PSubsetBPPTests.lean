/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PSubsetBPP
import CSLibExt.Computability.Complexity.BoolClosure

/-! Tests for `Cslib.Complexity.Classes.p_subset_bpp`. -/

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

-- Non-constant language: accept iff the first bit is `true` (empty input rejects).
private def startsWithTrue : DecisionProblem := fun x => x.headD false

private theorem startsWithTrue_mem_P : startsWithTrue ∈ P :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

-- Membership of a non-constant P language in BPP, plus its complement.
example : startsWithTrue ∈ BPP :=
  p_subset_bpp startsWithTrue_mem_P

example : startsWithTrueᶜ ∈ BPP :=
  p_subset_bpp (compl_mem_P startsWithTrue_mem_P)

-- Edge cases: constant accepting and constant rejecting languages.
example : (fun _ : List Bool => true) ∈ BPP :=
  p_subset_bpp (isPolyTime_dup.comp (isPolyTime_heads fun _ _ => true))

example : (fun _ : List Bool => false) ∈ BPP :=
  p_subset_bpp (isPolyTime_dup.comp (isPolyTime_heads fun _ _ => false))

-- Check the concrete yes/no BPP bounds on representative inputs of `startsWithTrue`.
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, IsPolyTime R ∧
    (3 * Set.ncard {r : Fin (p.eval [true].length) → Bool | R ([true], List.ofFn r) = true} ≥
      2 * 2 ^ (p.eval [true].length)) ∧
    (3 * Set.ncard {r : Fin (p.eval [false].length) → Bool | R ([false], List.ofFn r) = true} ≤
      2 ^ (p.eval [false].length)) ∧
    (3 * Set.ncard {r : Fin (p.eval ([] : List Bool).length) → Bool |
      R ([], List.ofFn r) = true} ≤ 2 ^ (p.eval ([] : List Bool).length)) := by
  obtain ⟨p, R, hR, hok⟩ := p_subset_bpp startsWithTrue_mem_P
  exact ⟨p, R, hR, (hok [true]).1 rfl, (hok [false]).2 rfl, (hok []).2 rfl⟩
