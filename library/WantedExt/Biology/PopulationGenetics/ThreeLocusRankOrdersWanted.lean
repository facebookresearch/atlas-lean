/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ThreeLocusRankOrders

/-!
# Rank orders of three-locus systems without sign epistasis

Of the `8! = 40320` rank orders of the eight genotypes of a biallelic three-locus system
(`Domains.Biology.PopulationGenetics.ThreeLocusRankOrders.RankOrder`), we state Crona's count:
exactly `384` have no sign epistasis and exactly `96` are compatible with additive fitness.

## References

* Kristina Crona, *Sign epistasis and the geometry of interactions*, arXiv:1802.05228v1 (2018),
  §2 (the three-locus rank orders); published as *Rank orders and signed interactions in
  evolutionary biology*, eLife 9 (2020) e51004.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.ThreeLocusRankOrdersWanted

open Domains.Biology.PopulationGenetics.ThreeLocusRankOrders

/-- **Three-locus rank orders without sign epistasis.** Of the `8! = 40320` rank orders of the
eight genotypes of a biallelic three-locus system (`card_rankOrder`), exactly `384` have no sign
epistasis, and exactly `96` are compatible with additive fitness; every rank order compatible
with additive fitness has no sign epistasis, so these `96` are among the `384`.

Source: [K. Crona, *Sign epistasis and the geometry of interactions* (§2, p. 5)][crona2018sign].
The source attributes the count `384` to Crona et al. (2017), says that the other `288` orders
imply rectangular order perturbations and that the remaining `96` are compatible with additive
fitness, and leaves both checks to the reader. -/
public theorem_wanted card_rankOrders_noSignEpistasis_additive :
    Nat.card {r : RankOrder // ¬ HasSignEpistasis r} = 384 ∧
      Nat.card {r : RankOrder // IsAdditiveCompatible r} = 96 ∧
      ∀ r : RankOrder, IsAdditiveCompatible r → ¬ HasSignEpistasis r

end WantedExt.Biology.PopulationGenetics.ThreeLocusRankOrdersWanted
