/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespanSatDecPolyManyOneRedMultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesReleaseMakespan

-- The same efficient reduction distinguishes a unit clause from conflicting units
-- and rejects a bitstring missing its formula terminator.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec
      (f (encodeCNF [[(3, true)]])) = true ∧
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec
      (f (encodeCNF [[(3, true)], [(3, false)]])) = false ∧
    multiprocessorTaskOpenShopTwoMachinesReleaseMakespanDec (f []) = false := by
  obtain ⟨f, hp, hf⟩ :=
    satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesReleaseMakespan
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf]
  have yes : IsSATEncoded (encodeCNF [[(3, true)]]) :=
    ⟨_, rfl, fun _ => true, by simp⟩
  have no : ¬ IsSATEncoded (encodeCNF [[(3, true)], [(3, false)]]) := by
    rintro ⟨φ, he, v, hv⟩
    obtain rfl := encodeCNF_injective he
    have ht := hv [(3, true)] (by simp)
    have hf' := hv [(3, false)] (by simp)
    simp at ht hf'
    simp_all
  have bad : ¬ IsSATEncoded [] := by
    rintro ⟨φ, he, _⟩
    have hh := decodeCNF_encodeCNF φ
    rw [he] at hh
    contradiction
  simp [satDec, SATLang, yes, no, bad]
