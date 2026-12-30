/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SatDecPolyManyOneRedTriangleFreeKColorability

/-! # Tests of the SAT reduction to triangle-free graph coloring -/

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TriangleFreeKColorability

-- At the threshold, the same map accepts the empty conjunction and rejects an empty clause.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    triangleFreeKColorabilityDec 3 (f (encodeCNF [])) = true ∧
    triangleFreeKColorabilityDec 3 (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_triangleFreeKColorability 3 le_rfl
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h]
  have yes : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have no : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨φ, hφ, v, hv⟩
    obtain rfl := encodeCNF_injective hφ
    simpa using hv [] (by simp)
  simp [satDec, yes, no]

-- Malformed SAT inputs are no-instances also for larger palettes.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    triangleFreeKColorabilityDec 5 (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_triangleFreeKColorability 5 (by decide)
  refine ⟨f, hf, ?_⟩
  rw [← h]
  have no : [] ∉ SATLang := by
    rintro ⟨φ, hφ, -⟩
    simp [encodeCNF] at hφ
  simp [satDec, no]
