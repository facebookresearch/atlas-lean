/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness

/-! # The reduction, including boundary cases of the dense decoder -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.DenseSAT

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    rectilinearTravelingSalesmanDec :=
  satDec_polyManyOneRed_rectilinearTravelingSalesman

example : IsPolyTime reduceDense := poly_reduceDense

example : reduceDense [true, false, true] = bitEncode Emit.square := rfl

example : rectilinearTravelingSalesmanDec (reduceDense []) = true := by
  classical
  rw [← reduceDense_correct, denseSatDec, decide_eq_true_eq]
  exact ⟨[], by simp [cnfSat, decodeCNF, decodeAux]⟩

example : rectilinearTravelingSalesmanDec (reduceDense [false, false]) = false := by
  classical
  rw [← reduceDense_correct, denseSatDec, decide_eq_false_iff_not, SAT]
  rintro ⟨v, hv⟩
  exact clauseSat_nil v (hv [] (List.mem_cons_self ..))

example : rectilinearTravelingSalesmanDec
    (reduceDense [true, true, false, false, false]) = true := by
  classical
  rw [← reduceDense_correct, denseSatDec, decide_eq_true_eq]
  exact ⟨[false], List.forall_mem_singleton.mpr ⟨0, false, rfl, rfl⟩⟩
