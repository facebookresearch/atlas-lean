/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoLocusCline.AlleleFrequencies

/-!
# Tests for the allele-frequency form of the two-locus cline model
-/

namespace DomainsTest.Biology.PopulationGenetics.TwoLocusClineAlleleFrequencies

open InnerProductSpace
open Domains.Biology.PopulationGenetics.TwoLocusCline
open MathlibExt.Biology.PopulationGenetics.Linkage (alleleFreqFst alleleFreqSnd linkageDiseq)
open scoped Laplacian

-- On the constant trajectory at the gamete `AB`, both allele frequencies are `1` and the linkage
-- disequilibrium is `0`, so the allele-frequency equation for `p_A` has zero right-hand side.
example {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (lam ε : ℝ) {x : Space n}
    (hx : x ∈ H.region) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 1 := by
  have h := (alleleFreq_linkageDiseq_equations H a b lam ε
    (constant_vertex_trajectory H a b 1 lam ε⁻¹ (true, true)) one_pos hx).1
  simpa [alleleFreqFst, linkageDiseq, vertex] using h

-- At the gamete `Ab` the linkage disequilibrium is `0` as well, and its equation reduces to a
-- zero derivative of the constant `D = 0`.
example {n : ℕ} (H : Habitat n) (a b : Space n → ℝ) (lam ε : ℝ) {x : Space n}
    (hx : x ∈ H.region) :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := by
  have h := (alleleFreq_linkageDiseq_equations H a b lam ε
    (constant_vertex_trajectory H a b 1 lam ε⁻¹ (true, false)) one_pos hx).2.2
  simpa [alleleFreqFst, alleleFreqSnd, linkageDiseq, vertex] using h

end DomainsTest.Biology.PopulationGenetics.TwoLocusClineAlleleFrequencies
