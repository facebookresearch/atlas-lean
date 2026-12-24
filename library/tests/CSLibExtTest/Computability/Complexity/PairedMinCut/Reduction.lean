/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PairedMinCut.Reduction

open MetaMathlibExt.TM2Program
open Cslib.Complexity Cslib.Complexity.Karp
open CSLibExt.Complexity.NPComplete.PairedMinCut

-- The public machine theorem covers every bit string, not only valid graph encodings.
example (x : List Bool) : ∃ flag S, RunLe Reduction.prog (50000 * (x.length + 1) ^ 4)
    ⟨some (.prep .rk), false, Reduction.init x⟩ ⟨some .done, flag, S⟩ ∧
    S (.code .O) = independentSetToPairedMinCut x := Reduction.run x false

example : IsPolyTime independentSetToPairedMinCut := isPolyTime_independentSetToPairedMinCut

example : PolyManyOneRed indSetDec pairedMinCutDec := indSetDec_polyManyOneRed_pairedMinCutDec

-- This is the original Wanted declaration's exact public type and name.
example : NPHard pairedMinCutDec := pairedMinCut_npHard
