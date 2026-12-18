/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.IndependentMutationOccurrences
import Mathlib.Tactic.NormNum

/-!
# Tests for independent mutation occurrences

Concrete acquisition probabilities and expectations exercise the depth sum,
geometric formula, critical probability, upper bound, growth regimes,
proportionality, peak profile, and height-one behavior.

Source: M. G. Jones, A. Khodaverdian, J. J. Quinn, M. M. Chan, J. A. Hussmann,
R. Wang, C. Xu, J. S. Weissman and N. Yosef, "Inference of single-cell phylogenies
from lineage tracing data using Cassiopeia", Genome Biology 21 (2020), 92,
Methods, "Theoretical analysis of parallel evolution", Eqs. (1) and (2).
https://doi.org/10.1186/s13059-020-02000-8 PMCID: PMC7155257.
-/

namespace DomainsTest.Biology.IndependentMutationOccurrences

open WantedExt.Biology.IndependentMutationOccurrencesWanted
open scoped BigOperators

private def depthThreeEdge : Edge 3 := ⟨⟨2, by decide⟩, fun _ => false⟩

example : (noiseLaw 3).real {u | Acquires (1 / 4) (1 / 2) u depthThreeEdge} = 9 / 128 := by
  have ht := expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := ht.1 3 depthThreeEdge
  norm_num [depthThreeEdge, depth] at he
  exact he

example : expectedOccurrences 3 (1 / 4) (1 / 2) = 19 / 16 := by
  have ht := expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := ht.2.1 3
  have hs : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [hs] at he
  exact he

example : expectedOccurrences 3 (3 / 4) (1 / 2) = 21 / 16 ∧
    expectedOccurrences 3 (3 / 4) (1 / 2) ≤ 3 / 2 := by
  have ht := expected_independent_occurrences (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · have he := ht.2.2.1 (by norm_num) 3
    norm_num at he
    exact he
  · have he := ht.2.2.2.2.1 (by norm_num) 3
    norm_num at he
    exact he

example : expectedOccurrences 3 (1 / 2) (1 / 2) = 3 / 2 := by
  have ht := expected_independent_occurrences (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := (ht.2.2.2.1 rfl 3).2
  norm_num at he
  exact he

example : Asymptotics.IsBigO Filter.atTop
    (fun h : ℕ => expectedOccurrences h (1 / 2) (1 / 2))
    (fun h : ℕ => Real.log ((2 : ℝ) ^ h)) := by
  exact (expected_independent_occurrences (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.1 rfl

example : Asymptotics.IsBigO Filter.atTop
    (fun h : ℕ => expectedOccurrences h (1 / 4) (1 / 2))
    (fun h : ℕ => Real.rpow ((2 : ℝ) ^ h) (Real.log (3 / 2) / Real.log 2)) := by
  have ht := expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  convert ht.2.2.2.2.2.2.1 (by norm_num) using 1; norm_num

example : expectedOccurrences 3 (1 / 4) (1 / 2) =
    (1 / 2) * expectedOccurrences 3 (1 / 4) 1 := by
  exact (expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2.1
    3 (1 / 2) (by norm_num) (by norm_num)

example : ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
    MonotoneOn (fun r : ℝ => expectedOccurrences 3 r (1 / 2)) (Set.Ioc 0 peak) ∧
    AntitoneOn (fun r : ℝ => expectedOccurrences 3 r (1 / 2)) (Set.Ico peak 1) ∧
    StrictMonoOn (fun r : ℝ => expectedOccurrences 3 r (1 / 2)) (Set.Ioc 0 peak) ∧
    StrictAntiOn (fun r : ℝ => expectedOccurrences 3 r (1 / 2)) (Set.Ico peak 1) := by
  have ht := expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨peak, hp, hm, ha, hs⟩ := ht.2.2.2.2.2.2.2.2.1 3 (by norm_num)
  exact ⟨peak, hp, hm, ha, hs (by norm_num)⟩

example : expectedOccurrences 2 (1 / 4) (1 / 2) = 5 / 8 ∧
    expectedOccurrences 2 (3 / 4) (1 / 2) = 9 / 8 ∧
    expectedOccurrences 2 (7 / 8) (1 / 2) = 35 / 32 := by
  have h₁ := (expected_independent_occurrences (1 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num) 2
  have h₂ := (expected_independent_occurrences (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num) 2
  have h₃ := (expected_independent_occurrences (7 / 8) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 (by norm_num) 2
  norm_num at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

example : expectedOccurrences 1 (3 / 4) (1 / 2) = 3 / 4 ∧
    MonotoneOn (fun r : ℝ => expectedOccurrences 1 r (1 / 2)) (Set.Ioo 0 1) ∧
    StrictMonoOn (fun r : ℝ => expectedOccurrences 1 r (1 / 2)) (Set.Ioo 0 1) := by
  have ht := expected_independent_occurrences (3 / 4) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨he, hm, hs⟩ := ht.2.2.2.2.2.2.2.2.2
  norm_num at he
  exact ⟨he, hm, hs (by norm_num)⟩

example : expectedOccurrences 3 (1 / 4) 0 = 0 ∧
    ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
      MonotoneOn (fun r : ℝ => expectedOccurrences 3 r 0) (Set.Ioc 0 peak) ∧
      AntitoneOn (fun r : ℝ => expectedOccurrences 3 r 0) (Set.Ico peak 1) := by
  have ht := expected_independent_occurrences (1 / 4) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := ht.2.2.1 (by norm_num) 3
  norm_num at he
  obtain ⟨peak, hp, hm, ha, _⟩ := ht.2.2.2.2.2.2.2.2.1 3 (by norm_num)
  exact ⟨he, peak, hp, hm, ha⟩

end DomainsTest.Biology.IndependentMutationOccurrences
