/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JuosanHardness

/-! # SAT to Juosan: the empty string and the empty conjunction -/

open Cslib.CookLevin MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Juosan

-- The empty string is malformed, whereas the encoding of the empty conjunction is a yes-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    juosanDec (f []) = false ∧ juosanDec (f (encodeCNF [])) = true := by
  classical
  obtain ⟨f,hf,h⟩ := satDec_polyManyOneRed_juosan
  have bad : [] ∉ SATLang := by
    rintro ⟨φ,he,_⟩
    have hl := encodeCNF_length φ
    rw [he,List.length_nil] at hl
    omega
  have good : encodeCNF [] ∈ SATLang := ⟨[],rfl,fun _ => false,by simp⟩
  refine ⟨f,hf,?_⟩
  rw [← h, ← h]
  simp [satDec,bad,good]
