/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MetricTravelingKSalespersonMemNP

/-!
# Certificates for METRIC TRAVELING K-SALESPERSON

Exercise the NP characterization on a noncanonical encoding with many more salespersons
than cities and on a symmetric matrix that fails just the triangle inequality.
-/

namespace CSLibExtTest.Complexity.NPComplete.MetricTravelingKSalespersonMemNP

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MetricTravelingKSalesperson

-- The final `[false]` decodes to 2, whose canonical code is `[false, true]`.
private def singletonRaw : List Bool :=
  delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode ([[0]] : List (List ℕ))) ++
    (delimit [] ++ (delimit (bitEncode (2 ^ 16 : ℕ)) ++ [false])))

private def nonmetric : MetricTravelingKSalespersonInstance :=
  (3, [[0, 1, 3], [1, 0, 1], [3, 1, 0]], 0, 1, 5)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∃ w, List.length w ≤ p.eval singletonRaw.length ∧ R (singletonRaw, w) = true) ∧
    ¬∃ w, List.length w ≤ p.eval (bitEncode nonmetric).length ∧
      R (bitEncode nonmetric, w) = true := by
  obtain ⟨p, R, hR, h⟩ := metricTravelingKSalesperson_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, mt (h _).mpr ?_⟩
  · have hd : bitDecode (α := MetricTravelingKSalespersonInstance) singletonRaw =
        some (1, [[0]], 0, 2 ^ 16, 2) := by decide
    simp only [metricTravelingKSalespersonDec, hd, decide_eq_true_eq]
    refine ⟨?_, [[0]], ?_⟩
    · unfold WellFormed TravelingRepairman.WellFormed toMetric TravelingRepairman.dist
      decide
    · unfold TravelingRepairman.routeLength TravelingRepairman.dist toMetric
      decide
  · simp only [metricTravelingKSalespersonDec, bitDecode_bitEncode, decide_eq_true_eq]
    have hn : ¬WellFormed nonmetric := by
      unfold nonmetric WellFormed TravelingRepairman.WellFormed toMetric TravelingRepairman.dist
      decide
    exact fun h => hn h.1

end CSLibExtTest.Complexity.NPComplete.MetricTravelingKSalespersonMemNP
