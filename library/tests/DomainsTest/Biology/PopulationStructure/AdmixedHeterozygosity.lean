/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationStructure.AdmixedHeterozygosity

/-!
# Tests for the admixed heterozygosity bound
-/

namespace DomainsTest.Biology.PopulationStructure.AdmixedHeterozygosity

open Convexity Matrix
open Domains.Biology.PopulationStructure.AdmixedHeterozygosity

-- Three sources on four allelic types: every admixture is at least as heterozygous as the least
-- heterozygous source.
example (source : Fin 3 → StdSimplex ℝ (Fin 4)) (w : StdSimplex ℝ (Fin 3)) :
    (⨅ k, (1 - ∑ j, ((source k).weights j) ^ 2)) ≤
      1 - ∑ j, (((Matrix.of fun k => ((source k).weights : Fin 4 → ℝ))ᵀ *ᵥ
        (w.weights : Fin 3 → ℝ)) j) ^ 2 := by
  have h := (admixed_heterozygosity_ge_min_source (by decide) (by decide) source).1 w
  exact h

-- The bound is attained at the vertex of a least heterozygous source.
example (source : Fin 3 → StdSimplex ℝ (Fin 4)) (k : Fin 3)
    (hk : 1 - ∑ j, ((source k).weights j) ^ 2 = ⨅ k', (1 - ∑ j, ((source k').weights j) ^ 2)) :
    1 - ∑ j, (((Matrix.of fun k => ((source k).weights : Fin 4 → ℝ))ᵀ *ᵥ
        ((StdSimplex.single k : StdSimplex ℝ (Fin 3)).weights : Fin 3 → ℝ)) j) ^ 2 =
      ⨅ k', (1 - ∑ j, ((source k').weights j) ^ 2) := by
  have h := (admixed_heterozygosity_ge_min_source (by decide) (by decide) source).2 k hk
  exact h

end DomainsTest.Biology.PopulationStructure.AdmixedHeterozygosity
