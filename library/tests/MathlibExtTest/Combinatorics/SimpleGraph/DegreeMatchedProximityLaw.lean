/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.DegreeMatchedProximityLaw

open SimpleGraph.NetworkProximity

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C T : Finset V) {B : ℕ} [NeZero B]

-- A point mass on a matched sample recovers both deterministic statistics.
example (d : {d : Fin B → Finset V × Finset V // IsDegreeMatchedSample G C T d}) :
    degreeMatchedProximityLaw G C T (PMF.pure d) =
      PMF.pure (proximityZScore G C T d.val, empiricalLowerTailFraction G C T d.val) := by
  rw [degreeMatchedProximityLaw, PMF.pure_map, empiricalProximity_real_Iic]

-- Every observation ties in the full-graph example. All indices count, even for repeats.
example (μ : PMF {d : Fin B → Finset V × Finset V //
    IsDegreeMatchedSample G Finset.univ Finset.univ d}) :
    degreeMatchedProximityLaw G Finset.univ Finset.univ μ = PMF.pure (none, 1) := by
  unfold degreeMatchedProximityLaw
  refine Eq.trans ?_ (PMF.map_const μ (none, 1))
  congr 1
  funext d
  have hzero (b : Fin B) : closestProximity G (d.val b).1 (d.val b).2 = 0 := by
    rw [(d.property b).1.eq_univ_of_eq_univ, (d.property b).2.eq_univ_of_eq_univ,
      closestProximity_self]
  rw [empiricalProximity_real_Iic, (proximityZScore_univ_eq_none d.property).2.2]
  simp [Function.const, empiricalLowerTailFraction, hzero, NeZero.ne B]

-- Both comparisons are strict and require a present score, including at sample size 1000.
example (μ : PMF {d : Fin 1000 → Finset V × Finset V // IsDegreeMatchedSample G C T d}) :
    (degreeMatchedProximityLaw G C T μ).toOuterMeasure
      {r | ∃ z, r.1 = some z ∧ z < -3 / 2 ∧ r.2 < 1 / 20} =
      μ.toOuterMeasure {d | IsProximal G C T d.val (-3 / 2) (1 / 20)} :=
  degreeMatchedProximityLaw_thresholds G C T μ
