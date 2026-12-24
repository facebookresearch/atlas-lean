/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.YuleExternalBranches
public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-!
# Plane embeddings of ranked Yule histories

* `toRankedHistory n h`: the ranked labelled history of the ordered history `yuleTree n h`.
* `yuleShape m h`: the ranked tree shape of `yuleTree (m + 1) h`, its history with the left-right
  order of the subtrees forgotten.
* `card_yuleShape_eq`: the target count of ordered histories with a prescribed ranked tree shape
  and the corresponding Yule probability.
-/

@[expose] public section

namespace WantedExt.Biology.YuleExternalBranchesWanted

open WantedExt.Biology.SpeciationCountsWanted (SplitHistory)
open MathlibExt.Biology.PopulationGenetics.Coalescent (RankedHistory RankedTreeShape)

/-- **The ranked labelled history of an ordered history.** Label the `n` leaves of the ordered
history `yuleTree n h` by `0, …, n - 1` from left to right. Read backward in time, the
coalescence at step `i < n - 1`, among `n - i` lineages ordered from left to right, undoes the
split `e = n - 2 - i`: it merges the adjacent lineages at positions `h e` and `h e + 1`.
`toRankedHistory n h` records these pairs in the encoding of `RankedHistory n`, where the merged
lineage takes the smaller position and the other lineages keep their order.

Source: introduced here, to read the ordered histories of F. Disanto and M. Fuchs, "Distribution
of External Branch Lengths in Yule Histories", The Electronic Journal of Combinatorics 30(3)
(2023), #P3.23; arXiv:2208.04804v1, Section 2, as ranked labelled histories. -/
def toRankedHistory (n : ℕ) (h : SplitHistory n) : RankedHistory n := fun i =>
  have hi := i.isLt
  have hp : (h ⟨n - 2 - i, by omega⟩ : ℕ) < n - 1 - i := by
    have := (h ⟨n - 2 - i, by omega⟩).isLt
    simp only at this
    omega
  ⟨{⟨h ⟨n - 2 - i, by omega⟩, by omega⟩, ⟨h ⟨n - 2 - i, by omega⟩ + 1, by omega⟩},
    Finset.card_pair (by simp [Fin.ext_iff])⟩

/-- **The ranked tree shape of an ordered history.** `yuleShape m h` is the ranked tree shape of
the ranked labelled history `toRankedHistory (m + 1) h`: the history of the ordered history
`yuleTree (m + 1) h`, with the left-right order of its subtrees forgotten, as a ranked tree shape
with `m + 1` leaves sampled at the same time.

Source: introduced here, for the histories of F. Disanto and M. Fuchs, "Distribution of External
Branch Lengths in Yule Histories", The Electronic Journal of Combinatorics 30(3) (2023), #P3.23;
arXiv:2208.04804v1, Section 2. -/
def yuleShape (m : ℕ) (h : SplitHistory (m + 1)) : RankedTreeShape (m + 1) 1 :=
  (toRankedHistory (m + 1) h).rankedTreeShape

open scoped Classical in
/-- **Plane embeddings and Yule probability of a history.** Let `t` be a ranked tree shape with
`m + 1` leaves and `c = t.cherries` cherries. Exactly `2 ^ (m - c)` split histories `h` of size
`m + 1`, that is ordered histories `yuleTree (m + 1) h`, have the history `t`
(`yuleShape m h = t`), and consequently the Yule probability of the history `t` is
`yuleProb (m + 1) (yuleShape m · = t) = 2 ^ (m - c) / m!`. This is the probability of the history
with its ranks and without left-right orientation, not that of one ordered history and not that
of a shape without ranks.

Source: F. Disanto and M. Fuchs, "Distribution of External Branch Lengths in Yule Histories",
The Electronic Journal of Combinatorics 30(3) (2023), #P3.23, https://doi.org/10.37236/11438;
read in the preprint arXiv:2208.04804v1, Section 2: for a history `t` of `n` leaves with `c(t)`
cherries, `2^{n-1-c(t)}` is the number of plane embeddings of `t` and `2^{n-1-c(t)}/(n-1)!` its Yule
probability, which the authors cite from N. A. Rosenberg, Ann. Comb. 10 (2006), 129–146. Here
`n = m + 1`. -/
public theorem_wanted card_yuleShape_eq (m : ℕ) (t : RankedTreeShape (m + 1) 1) :
    (Finset.univ.filter fun h : SplitHistory (m + 1) => yuleShape m h = t).card =
        2 ^ (m - t.cherries) ∧
      yuleProb (m + 1) (fun h => yuleShape m h = t) = (2 : ℝ) ^ (m - t.cherries) / m.factorial

/-! ### Small cases -/

-- The caterpillar of size `4` has one cherry: `card_yuleShape_eq` counts `2 ^ (3 - 1) = 4` plane
-- embeddings of its history.
example : (toRankedHistory 4 fun _ => 0).cherries = 1 := by decide

-- The balanced history of size `4` has two cherries: `card_yuleShape_eq` counts `2 ^ (3 - 2) = 2`
-- plane embeddings of it.
example : (toRankedHistory 4 fun e => if e.val = 2 then 2 else 0).cherries = 2 := by decide

end WantedExt.Biology.YuleExternalBranchesWanted
