/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Machine

/-! # Compiling the empty word and a one-clause padded formula -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Emit Lanes

example : IsPolyTime compile := poly_compile

example : compile [] = bitEncode square := rfl

example :
    let p := circuit 1 [some false] []
    compile [true, false, true, false, false, true] =
      bitEncode (cloud (field p.gates p.signals)) :=
  compile_eq 1 [some false] [] (by decide)

example :
    rectilinearTravelingSalesmanDec (compile [true, false, true, false, false, true]) = true := by
  have he := compile_eq 1 [some false] [] (by decide)
  apply Eq.mpr (congrArg (fun w => rectilinearTravelingSalesmanDec w = true) he)
  apply (circuit_iff (by decide : 0 < 1) [some false] []).mpr
  exact ⟨[false], rfl, List.forall_mem_singleton.mpr ⟨0, false, rfl, rfl⟩⟩
