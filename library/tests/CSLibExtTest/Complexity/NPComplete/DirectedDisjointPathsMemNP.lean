/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedDisjointPathsMemNP

/-!
# Tests for the directed disjoint paths verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedDisjointPaths

private def accepts (i : DirectedDisjointPathsInstance) (paths : List (List ℕ)) : Bool :=
  verifyPaths (bitEncode i, bitEncode paths)

-- The streaming scan is opaque: use its specification for the global distinctness test.
private theorem distinct_paths (paths : List (List ℕ)) :
    distinctBy (fun b c => decide (Computability.decodeNat b = Computability.decodeNat c))
      (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (bitEncode paths)) =
        decide paths.flatten.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact distinctBy_iff (fun _ _ _ _ hp hq => by
      rw [decide_eq_true_iff, Option.some.inj hp, Option.some.inj hq])
    (unframe_paths (bitDecode_bitEncode paths))

-- No terminals require no paths; equal endpoints admit a singleton but not an empty path.
example : accepts (0, [], []) [] = true ∧ accepts (1, [], [(0, 0)]) [[0]] = true ∧
    accepts (1, [], [(0, 0)]) [[]] = false ∧ accepts (1, [], [(0, 0)]) [] = false := by
  simp only [accepts, verifyPaths, checkPathsRaw, distinct_paths]
  decide +kernel

-- A singleton at an internal vertex conflicts with an otherwise valid path.
example : accepts (4, [(0, 1), (1, 2)], [(0, 2), (3, 3)]) [[0, 1, 2], [3]] = true ∧
    accepts (4, [(0, 1), (1, 2)], [(0, 2), (1, 1)]) [[0, 1, 2], [1]] = false := by
  simp only [accepts, verifyPaths, checkPathsRaw, distinct_paths]
  decide +kernel

-- Reversed arcs, a wrong target, a repeated vertex and an out-of-range endpoint.
example : accepts (2, [(1, 0)], [(0, 1)]) [[0, 1]] = false ∧
    accepts (2, [(0, 1)], [(0, 0)]) [[0, 1]] = false ∧
    accepts (2, [(0, 1), (1, 0)], [(0, 0)]) [[0, 1, 0]] = false ∧
    accepts (1, [], [(1, 1)]) [[1]] = false := by
  simp only [accepts, verifyPaths, checkPathsRaw, distinct_paths]
  decide +kernel

-- Two different payloads for vertex 2 must still count as a repetition, also within arcs.
example : distinctBy (fun b c => decide (Computability.decodeNat b = Computability.decodeNat c))
      (delimit [false] ++ delimit [false, true]) = false ∧
    distinctBy MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph.pairEqRaw
      (delimit (delimit [] ++ [false]) ++ delimit (delimit [] ++ [false, true])) = false := by
  decide

example : verifyPaths ([], []) = false ∧
    verifyPaths (bitEncode ((0, [], []) : DirectedDisjointPathsInstance), [true]) = false := by
  decide

example : directedDisjointPathsDec ∈ Cslib.Complexity.NP := directedDisjointPaths_mem_NP

end CSLibExtTest.Complexity.NPComplete.DirectedDisjointPathsMemNP
