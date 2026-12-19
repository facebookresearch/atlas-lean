/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.InternodeDistanceVariance

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open WantedExt.Biology.InternodeDistanceVarianceWanted

private def balancedProbe : SpeciesTree 4 :=
  .node (.node (.leaf 0) (.leaf 1) 0) (.node (.leaf 2) (.leaf 3) 0) 0

example : balancedProbe.NonnegLengths := by simp [balancedProbe, SpeciesTree.NonnegLengths]

example : WellFormed balancedProbe := by
  change (({0} + {1}) + ({2} + {3}) : Multiset (Fin 4)) = (Finset.univ : Finset (Fin 4)).val
  decide +kernel

example : internodeDistance balancedProbe.clusters 0 1 = 2 := by decide +kernel
example : internodeDistance balancedProbe.clusters 0 2 = 3 := by decide +kernel
example : internodeDistance balancedProbe.clusters 0 0 = 0 := by decide +kernel
example : internodeDistance (∅ : Finset (Finset (Fin 4))) 0 1 = 0 := by decide +kernel

example (T : SpeciesTree 4) (x y : Fin 4) : internodeVariance T 0 x y = 0 := by
  classical
  simp [internodeVariance, internodeMean, internodeEstimator]

example : ∃ C f₀ : ℝ, 0 < C ∧ 0 < f₀ ∧
    ∀ (n : ℕ), 4 ≤ n → ∀ (f : ℝ), 0 < f → f ≤ f₀ →
      ∃ (T : SpeciesTree n) (pendant : Fin n → ℝ),
        WellFormed T ∧ T.NonnegLengths ∧ ShortestBranchLength T pendant f ∧
        ∀ (m : ℕ), 1 ≤ m →
          (∀ x y : Fin n,
            C * (internodeDistance T.clusters x y : ℝ) / (m : ℝ) ≤
              internodeVariance T m x y) ∧
          C * (n : ℝ) / (m : ℝ) ≤
            sSup (Set.range fun p : Fin n × Fin n => internodeVariance T m p.1 p.2) :=
  exists_speciesTree_internodeVariance_lower_bound

#print axioms WantedExt.Biology.InternodeDistanceVarianceWanted.exists_speciesTree_internodeVariance_lower_bound
