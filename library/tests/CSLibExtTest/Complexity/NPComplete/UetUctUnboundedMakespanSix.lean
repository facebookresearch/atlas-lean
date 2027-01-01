/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

/-!
# Testing the reduction on a unit clause, a contradiction and an invalid code
-/

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.UetUctUnboundedMakespanSix

example : ∃ f, Cslib.Complexity.IsPolyTime f ∧
    uetUctUnboundedMakespanSixDec (f (encodeCNF [[(7, true)]])) = true ∧
    uetUctUnboundedMakespanSixDec (f (encodeCNF [[(7, true)],[(7, false)]])) = false ∧
    uetUctUnboundedMakespanSixDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_uetUctUnboundedMakespanSix
  refine ⟨f, hf,?_⟩
  rw [← h, ← h, ← h]
  have yes : IsSATEncoded (encodeCNF [[(7, true)]]) :=
    ⟨_, rfl, fun _ => true, by simp⟩
  have no : ¬ IsSATEncoded (encodeCNF [[(7, true)],[(7, false)]]) := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have a := hv [(7, true)] (by simp)
    have b := hv [(7, false)] (by simp)
    simp at a b
    simp_all
  have bad : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he,-⟩
    have := encodeCNF_length φ
    rw [he, List.length_nil] at this
    omega
  simp [satDec, SATLang, yes, no, bad]
