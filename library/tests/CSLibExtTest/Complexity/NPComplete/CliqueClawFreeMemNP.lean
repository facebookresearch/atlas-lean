/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueClawFreeMemNP

/-!
# Tests for CLIQUE on claw-free graphs
-/

namespace CSLibExtTest.Complexity.NPComplete.CliqueClawFreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete CliqueClawFree

example : cliqueClawFreeDec ∈ Cslib.Complexity.NP := cliqueClawFree_mem_NP

-- No edge endpoint is available for the singleton certificate.
example (n : ℕ) :
    cliqueClawFreeDec (bitEncode ((n + 1, [], 1) : CliqueClawFreeInstance)) = true := by
  simp only [cliqueClawFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, {⟨0, Nat.succ_pos n⟩}, by simp, by simp⟩
  simp [WellFormed, Graph, SimpleGraph.IsClawFree, Cslib.Complexity.Karp.edgeGraph]

private abbrev path : CliqueClawFreeInstance := (3, [(1, 0), (1, 2)], 2)

-- The certificate may list the endpoints in the opposite order to the edge.
example : check (bitEncode path) (bitEncode [0, 1]) = true := by
  rw [check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold GraphColoring.WellFormed
  decide

example : check (bitEncode path) (bitEncode [0, 2]) = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold GraphColoring.WellFormed
  decide

-- Different payloads for the same vertex cannot pad a clique.
example : check (bitEncode path) (delimit [false] ++ delimit [false, true]) = false := by
  have hd : bitDecode (delimit [false] ++ delimit [false, true]) = some [2, 2] := rfl
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _) hd]
  simp

example : check (bitEncode ((2, [(0, 1), (1, 0)], 2) : CliqueClawFreeInstance))
    (bitEncode [0, 1]) = false := by
  rw [← Bool.not_eq_true, check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold GraphColoring.WellFormed
  decide

-- The edge certificate passes, but an induced claw disqualifies the graph.
private abbrev star : CliqueClawFreeInstance := (4, [(0, 1), (0, 2), (0, 3)], 2)

example : check (bitEncode star) (bitEncode [0, 1]) = true ∧
    cliqueClawFreeDec (bitEncode star) = false := by
  have h : ¬ WellFormed star := by
    intro hw
    apply hw.2.1
    refine ⟨0, 1, 2, 3, ?_⟩
    simp [Graph, star, Cslib.Complexity.Karp.edgeGraph]
  rw [check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  exact ⟨by unfold GraphColoring.WellFormed; decide,
    by simp [cliqueClawFreeDec, bitDecode_bitEncode, h]⟩

example : cliqueClawFreeDec [true] = false := by rfl

end CSLibExtTest.Complexity.NPComplete.CliqueClawFreeMemNP
