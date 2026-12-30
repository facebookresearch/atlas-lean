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

The theorem in the form stated for the problem; the check on a network with two paths from the
source to the sink, whose second bundle lets one unit through, which passes with a certificate
routing one unit along the first path and fails with requirement `2`, with a certificate that
overloads a bundle and with a wrong mask; the certificate that the completeness proof builds from a
flow; acceptance of the network through soundness; and raw pairs and numbers that write one number
in two ways, which compare equal and of which only the canonical writing passes the canonical-form
tests.
-/

namespace CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles

-- The theorem, in the form stated for the problem.
example : integralFlowBundlesDec ∈ Cslib.Complexity.NP :=
  integralFlowBundles_mem_NP

-- Four vertices with the paths `0 → 1 → 3` and `0 → 2 → 3` from the source `0` to the sink `3`;
-- the bundle of the arcs leaving the source has capacity `2`, that of the arcs entering the sink
-- capacity `1`; the requirement is `R`.
private abbrev diamond (R : ℕ) : IntegralFlowBundlesInstance :=
  (4, [(0, 1), (1, 3), (0, 2), (2, 3)], 0, 3, [([(0, 1), (0, 2)], 2), ([(1, 3), (2, 3)], 1)], R)

-- One unit along `0 → 1 → 3`: the copy of the arcs, the flows, the bundle masks with their slacks,
-- and the records of the vertices `1`, `2` and of the sink `3`.
private abbrev pathCert : List (ℕ × ℕ) × List ℕ × List (List Bool × ℕ) ×
    List (ℕ × List Bool × List Bool × ℕ × ℕ) :=
  ([(0, 1), (1, 3), (0, 2), (2, 3)], [1, 1, 0, 0],
    [([true, false, true, false], 1), ([false, true, false, true], 0)],
    [(1, [true, false, false, false], [false, true, false, false], 1, 0),
      (2, [false, false, true, false], [false, false, false, true], 0, 0),
      (3, [false, true, false, true], [false, false, false, false], 1, 1)])

-- The certificate passes for requirement `1`.
example : check (diamond 1) pathCert = true := by
  decide

-- The excess `1` at the sink is below the requirement `2`.
example : check (diamond 2) pathCert = false := by
  decide

-- One unit along each path puts `2` on the bundle of capacity `1`.
example : check (diamond 1) ([(0, 1), (1, 3), (0, 2), (2, 3)], [1, 1, 1, 1],
    [([true, false, true, false], 0), ([false, true, false, true], 0)],
    [(1, [true, false, false, false], [false, true, false, false], 1, 0),
      (2, [false, false, true, false], [false, false, false, true], 1, 0),
      (3, [false, true, false, true], [false, false, false, false], 2, 2)]) = false := by
  decide

-- A mask of the vertex `1` that also marks the arc `0 → 2` fails.
example : check (diamond 1) ([(0, 1), (1, 3), (0, 2), (2, 3)], [1, 1, 0, 0],
    [([true, false, true, false], 1), ([false, true, false, true], 0)],
    [(1, [true, false, true, false], [false, true, false, false], 1, 0),
      (2, [false, false, true, false], [false, false, false, true], 0, 0),
      (3, [false, true, false, true], [false, false, false, false], 1, 1)]) = false := by
  decide

-- One unit along `0 → 2 → 3`, as a function on pairs of vertices.
private def lowerPath : Fin 4 → Fin 4 → ℕ := fun u v =>
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) then 1 else 0

-- The certificate that the completeness proof builds from that flow passes.
example : check (diamond 1) (certificateOf (diamond 1)
    ([(0, 1), (1, 3), (0, 2), (2, 3)].map (flowAt lowerPath))) = true := by
  decide

-- By soundness, the decision problem accepts the network with requirement `1`.
example : integralFlowBundlesDec (bitEncode (diamond 1)) = true := by
  obtain ⟨hw, hf⟩ := check_sound (i := diamond 1) (c := pathCert) (by decide) (by decide)
  simp [integralFlowBundlesDec, hw, hf]

-- The number `2` is written `[false, true]` canonically and `[false]` otherwise; raw pairs that
-- write `(0, 2)` both ways compare equal.
example : pairEqRaw (delimit [] ++ [false, true]) (delimit [] ++ [false]) = true := by
  decide

-- Only the canonical writing passes the canonical-form test.
example : canonPairRaw [] (delimit [] ++ [false, true]) = true := by
  decide

example : canonPairRaw [] (delimit [] ++ [false]) = false := by
  decide

-- A copy of the arc list `[(0, 2)]` and flows `[2]`, written canonically or not.
example : canonRaw (delimit (delimit [] ++ [false, true])) (delimit [false, true]) = true := by
  decide

example : canonRaw (delimit (delimit [] ++ [false, true])) (delimit [false]) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.IntegralFlowBundlesMemNP
