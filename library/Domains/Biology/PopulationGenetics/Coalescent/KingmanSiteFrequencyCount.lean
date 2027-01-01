/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.MutationPairwise

/-!
# Site-frequency counts from branch mutations

The unfolded site-frequency count of a Kingman genealogy is the sum of the infinite-sites
mutation counts on the branch segments with the given number of sampled descendants.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent

/-- For a Kingman genealogy of `n` sampled leaves with ranked history `h` and real epoch lengths
`t`, and a class `1 ≤ i < n` (so `n ≥ 2`), the unfolded count `ξᵢ` is the sum of `M b` over
segments `b` in epochs `2 ≤ k ≤ n` for which `(branchBlock h b).card = i`. The mutations at
distinct sites on such a segment are carried by exactly its sampled descendants. The function of
the branch-count vector `M` is packaged with its a.e. measurability for the conditional count law
`kingmanMutationKernel n θ t`: independent Poisson counts with mean `(θ / 2) * max (t k) 0`
on each branch of epoch `k`, for finite `θ ≥ 0`.

Source: [M. Birkner, J. Blath and B. Eldon, *Statistical properties of the site-frequency spectrum
associated with Λ-coalescents* (arXiv:1305.6043v2, Eq. (2), Kingman specialization; Appendix A.6,
Eq. (27), p. 50)][birkner-blath-eldon-2013] (not read; unverified). -/
def kingmanSiteFrequencyCount {n : ℕ} (h : RankedHistory n) (t : Icc 2 n → ℝ) (θ : ℝ≥0)
    (i : Ico 1 n) :
    {ξ : (KingmanBranch n → ℕ) → ℕ // AEMeasurable ξ (kingmanMutationKernel n θ t)} :=
  ⟨fun M => ∑ b : KingmanBranch n, if (branchBlock h b).card = (i : ℕ) then M b else 0,
    (Finset.measurable_sum _ fun b _ => by
      split_ifs
      · exact measurable_pi_apply b
      · exact measurable_const).aemeasurable⟩

end MathlibExt.Biology.PopulationGenetics.Coalescent
