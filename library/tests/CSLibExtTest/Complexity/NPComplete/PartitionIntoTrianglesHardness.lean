/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesHardness
import CSLibExt.Computability.Complexity.DenseSAT

/-!
# Boundary cases for the triangle partition reduction
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesHardness

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
open Cslib.Complexity.DenseSAT

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec partitionIntoTrianglesDec :=
  satDec_polyManyOneRed_partitionIntoTriangles

example : target [] = (0, []) := by decide

example : PartitionIntoTrianglesFeasible (target []) := by
  exact ⟨[], List.Perm.nil, by simp, by simp⟩

example : ¬PartitionIntoTrianglesFeasible (target (encodeCNF [[]])) := by
  intro h
  obtain ⟨a, ha⟩ := sat_of_feasible h
  rw [decodeCNF_encodeCNF] at ha
  exact clauseSat_nil a (ha [] (by simp))

example (b : Bool) : PartitionIntoTrianglesFeasible (target (encodeCNF [[some b]])) := by
  apply feasible_of_sat
  rw [SAT, decodeCNF_encodeCNF]
  refine ⟨[b], fun c hc => ?_⟩
  obtain rfl := List.mem_singleton.mp hc
  exact ⟨0, b, rfl, rfl⟩

example : ¬PartitionIntoTrianglesFeasible (target (encodeCNF [[some true], [some false]])) := by
  intro h
  obtain ⟨a, ha⟩ := sat_of_feasible h
  rw [decodeCNF_encodeCNF] at ha
  have unit (b : Bool) : a[0]? = some b := by
    obtain ⟨k, c, hk, hc⟩ := ha [some b] (by cases b <;> simp)
    cases k with
    | zero => simp at hk; exact hk ▸ hc
    | succ k => simp at hk
  exact Bool.noConfusion (Option.some.inj ((unit true).symm.trans (unit false)))

end CSLibExtTest.Complexity.NPComplete.PartitionIntoTrianglesHardness
