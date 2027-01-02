/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.MachineLearning.KLPEScore

/-! # Tests for `Domains.MachineLearning.KLPEScore`

For two sample points and `K = 1`, both sample radii are the distance between the sample points and
the test radius is the smaller distance from the test point. The values hold for every metric on
the cube. -/

namespace DomainsTest.MachineLearning.KLPEScore

open Domains.Biology.CancerGenomics.TemporalProgressionDistance Domains.MachineLearning.KLPEScore

variable {E : Type*} [PseudoMetricSpace E]

private theorem sampleRadius_two (p q : E) (i : Fin 2) : knnDistance ![p, q] 1 i = dist p q := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · simp [knnDistance, h0]
  · simp [knnDistance, h1, dist_comm]

private theorem testRadius_two (p q η : E) (h : dist η p ≤ dist η q) :
    knnDistance (fun j : Option (Fin 2) => j.elim η ![p, q]) 1 none = dist η p := by
  have h0 : ((Finset.univ : Finset (Option (Fin 2))).erase none).val =
      some 0 ::ₘ {some 1} := by decide
  rw [knnDistance, h0]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  rw [Multiset.sort_cons]
  · simp
  · simpa using h

private theorem klpeScore_two {d : ℕ} (metric : MetricSpace (Fin d → unitInterval))
    (p q η : Fin d → unitInterval) (h : metric.dist η p ≤ metric.dist η q) :
    klpeScore metric ![p, q] 1 η = if metric.dist η p ≤ metric.dist p q then 1 else 0 := by
  let : PseudoMetricSpace (Fin d → unitInterval) := metric.toPseudoMetricSpace
  have hs := sampleRadius_two p q
  have ht := testRadius_two p q η h
  simp only [klpeScore, hs, ht, Fin.sum_univ_two]
  split_ifs <;> norm_num

-- A test point equal to a sample point has test radius `0` and score `1`.
example {d : ℕ} (metric : MetricSpace (Fin d → unitInterval)) (p q : Fin d → unitInterval) :
    klpeScore metric ![p, q] 1 p = 1 := by
  let : PseudoMetricSpace (Fin d → unitInterval) := metric.toPseudoMetricSpace
  rw [klpeScore_two _ _ _ _ ((dist_self p).trans_le dist_nonneg)]
  exact ite_eq_left ((dist_self p).trans_le dist_nonneg)

-- Equal sample points keep their multiplicity: both sample radii are `0`, and any other test point
-- scores `0`.
example {d : ℕ} (metric : MetricSpace (Fin d → unitInterval)) (p η : Fin d → unitInterval)
    (h : η ≠ p) : klpeScore metric ![p, p] 1 η = 0 := by
  rw [klpeScore_two _ _ _ _ le_rfl]
  refine ite_eq_right (not_le.2 ?_)
  exact (@dist_self _ metric.toPseudoMetricSpace p).trans_lt (@dist_pos _ metric η p |>.2 h)

-- The comparison is weak: if all three points agree, every radius is `0` and the score is `1`.
example {d : ℕ} (metric : MetricSpace (Fin d → unitInterval)) (p : Fin d → unitInterval) :
    klpeScore metric ![p, p] 1 p = 1 := by
  rw [klpeScore_two _ _ _ _ le_rfl]
  exact ite_eq_left le_rfl

end DomainsTest.MachineLearning.KLPEScore
