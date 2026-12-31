/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntegralFlowBundlesMemNP

/-!
# INTEGRAL FLOW WITH BUNDLES belongs to NP: tests

On a diamond network, test a unit flow along each path, an unmet requirement, a bundle overload,
and a violation of conservation. Also check the length of the flow list, repeated arcs in a bundle
and in the graph, and two encodings of the same pair and flow list.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles

-- The theorem, in the form stated for the problem.
example : integralFlowBundlesDec ∈ Cslib.Complexity.NP :=
  integralFlowBundles_mem_NP

-- Four vertices with the paths `0 → 1 → 3` and `0 → 2 → 3` from the source `0` to the sink `3`;
-- the bundle of the arcs leaving the source has capacity `2`, that of the arcs entering the sink
-- capacity `1`; the requirement is `R`.
private abbrev diamond (R : ℕ) : IntegralFlowBundlesInstance :=
  (4, [(0, 1), (1, 3), (0, 2), (2, 3)], 0, 3, [([(0, 1), (0, 2)], 2), ([(1, 3), (2, 3)], 1)], R)

-- One unit along `0 → 1 → 3`.
private abbrev pathCert : List ℕ := [1, 1, 0, 0]

example : check (diamond 1) pathCert = true := by
  decide

-- The excess `1` at the sink is below the requirement `2`.
example : check (diamond 2) pathCert = false := by
  decide

-- One unit along each path puts `2` on the bundle of capacity `1`.
example : check (diamond 1) [1, 1, 1, 1] = false := by
  decide

-- The arc `0 → 2` cannot supply the unit leaving vertex `1`.
example : check (diamond 1) [0, 1, 1, 0] = false := by
  decide

-- Omitting a zero flow would give the same sums but fails the length check.
example : check (diamond 1) [1, 1, 0] = false := by
  decide

-- A repeated entry within a bundle counts once; a repeated graph arc is malformed.
example : check (3, [(0, 1)], 0, 1, [([(0, 1), (0, 1)], 1)], 1) [1] = true := by
  decide

example : check (3, [(0, 1), (0, 1)], 0, 1, [([(0, 1)], 1)], 1) [1, 0] = false := by
  decide

-- One unit along `0 → 2 → 3`, as a function on pairs of vertices.
private def lowerPath : Fin 4 → Fin 4 → ℕ := fun u v =>
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 1 else 0

-- The certificate that the completeness proof builds from that flow passes.
example : check (diamond 1) ((diamond 1).2.1.map (flowAt lowerPath)) = true := by
  decide

-- By soundness, the decision problem accepts the network with requirement `1`.
example : integralFlowBundlesDec (bitEncode (diamond 1)) = true := by
  obtain ⟨hw, hf⟩ := check_sound (i := diamond 1) (F := pathCert) (by decide)
  simp [integralFlowBundlesDec, hw, hf]

-- Both forms decode to `(0, 2)`, but only the first is the canonical encoding.
example : bitDecode (delimit [] ++ [false, true]) = some (0, 2) ∧
    bitDecode (delimit [] ++ [false]) = some (0, 2) := by
  decide

example : bitEncode (0, 2) = delimit [] ++ [false, true] ∧
    bitEncode (0, 2) ≠ delimit [] ++ [false] := by
  decide

-- Likewise for the flow list `[2]`.
example : bitDecode (delimit [false, true]) = some [2] ∧ bitDecode (delimit [false]) = some [2] := by
  decide

example : bitEncode [2] = delimit [false, true] ∧ bitEncode [2] ≠ delimit [false] := by
  decide

end CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesMemNP
