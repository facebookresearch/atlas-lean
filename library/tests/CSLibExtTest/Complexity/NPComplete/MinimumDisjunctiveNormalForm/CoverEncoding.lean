/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.CoverEncoding
import MathlibExt.Computability.TuringMachine.Composition

/-! Encoding a variable-width table with a repeated index in its extra support. -/

open MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm.Cover
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding StreamScan

example {n : List Bool → ℕ} (hn : PolyCount n) :
    IsPolyTime fun w => bitEncode (table (n w + 1) 1 [{0, n w}]) := by
  have hr := hn.add (PolyCount.const 1)
  apply poly_table (r := fun w => n w + 1) (k := fun _ => 1) (d := fun w => [{0, n w}])
    hr (PolyCount.const 1)
  · intro w s hs
    obtain rfl := List.mem_singleton.mp hs
    simp [Finset.insert_subset_iff]
  · simp only [List.flatMap_singleton]
    exact (PolySupport.write hr (PolySupport.insert (PolyCount.const 0)
      (PolySupport.insert hn PolySupport.empty))).comp polyDelimit
