/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Circuit

/-! # A satisfiable circuit and incompatible checks on the same variable -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Lanes Cslib.Complexity.DenseSAT

example : slots 3 [none, some false] = [none, some false, none] := by decide

example :
    let p := circuit 2 [some true] [[none, some false]]
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field p.gates p.signals))) = true := by
  apply (circuit_iff (by decide : 0 < 2) [some true] [[none, some false]]).mpr
  exact ⟨[true, false], rfl, List.forall_mem_cons.mpr ⟨⟨0, true, rfl, rfl⟩,
    List.forall_mem_singleton.mpr ⟨1, false, rfl, rfl⟩⟩⟩

example :
    let p := circuit 1 [some true] [[some false]]
    rectilinearTravelingSalesmanDec (bitEncode (cloud (field p.gates p.signals))) ≠ true := by
  intro p h
  obtain ⟨v, hv, hc⟩ := (circuit_iff (by decide : 0 < 1) [some true] [[some false]]).mp h
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hv
  obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp hc
  obtain ⟨_ | i, b, hb, ha⟩ := h₁
  · obtain ⟨_ | j, d, hd, he⟩ := List.forall_mem_singleton.mp h₂
    · simp at hb ha hd he
      grind
    · simp at hd
  · simp at hb
