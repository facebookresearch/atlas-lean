/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KFlowAndCompression

/-! # Checks for the path-count kernel lower bound -/

open Domains.Biology.ComputationalBiology.FlowDecomposition
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted
open Cslib.Complexity.AndCompression MetaMathlibExt.BitstringEncoding

example : HasPolyKernel kfdParam → Cslib.Complexity.NP ⊆ coNPPoly :=
  np_subset_coNPPoly_of_hasPolyKernel_kfdParam

-- Repeated weights are different arcs. A disabled slot imposes no restriction.
example : kfdParam (bitEncode (Kernel.layers [2,2] 4 [0,2,4])) 2 = true := by
  apply (Kernel.layers_iff [2,2] [0,2,4] (by decide) (by decide)).2
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨∅, rfl⟩, ⟨{0}, by decide⟩, ⟨{0,1}, by decide⟩⟩

-- No subset of the first cut has weight one.
example : kfdParam (bitEncode (Kernel.layers [2,2] 4 [1])) 2 ≠ true := by
  intro h
  obtain ⟨S, hs⟩ := (Kernel.layers_iff [2,2] [1] (by decide) (by decide)).1 h 1 (by simp)
  have ht (i : Fin [2,2].length) : [2,2].get i = 2 := by revert i; decide
  simp_rw [ht] at hs
  simp at hs

example : Kernel.padList ([false], [false,false,false]) = [false,true,false] := by decide
example : Kernel.padList ([], [false,false,false]) = [true,false,false] := by decide

example : Padded (d := 3) (fun i => decide (i.val = 0)) 1 := by unfold Padded; decide
example : ¬ Padded (d := 3) (fun i => decide (i.val = 2)) 1 := by unfold Padded; decide
