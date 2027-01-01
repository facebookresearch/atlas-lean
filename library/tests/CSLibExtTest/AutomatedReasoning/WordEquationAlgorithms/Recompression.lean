/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.Recompression

open Cslib.AutomatedReasoning.StringConstraints
open Cslib.AutomatedReasoning.StringConstraints.RecompressionWanted

private def start : State Bool Unit :=
  Initial ⟨[.inr (), .inl true], [.inl false, .inl true, .inl true]⟩ (fun _ => [false, true])

private theorem start_valid : Valid start := by
  simp [start, Initial, Valid, WordEq.NonerasingSolution, WordEq.Satisfies, WordEq.Occurs,
    evalWord, Earlier]

example : recompression.accepts start = false := by rfl

example : recompression.interpret start = [false, true, true] := by rfl

example : ∃ t, recompression.next start t ∧ Valid t ∧
    recompression.interpret t = [false, true, true] := by
  let b := BlockComp (Cut start)
  let Γ := Alphabet b.equation
  let t := Round Γ Γ (Round Γ ∅ b)
  have h : recompression.next start t := by
    apply (recompression.next_iff _ _).mpr
    exact ⟨by simp [Terminal, start, Initial], ∅, Γ, Finset.empty_subset _, le_rfl, rfl⟩
  exact ⟨t, h, recompression.run_interpretation _ _ start_valid (.single h)⟩

example : recompression.accepts (Initial (V := Unit) (α := Bool) ⟨[], []⟩ (fun _ => [])) =
    true := by rfl

example : recompression.accepts
    (Initial (V := Unit) ⟨[.inl false], [.inl true]⟩ (fun _ => [])) = false := by rfl
