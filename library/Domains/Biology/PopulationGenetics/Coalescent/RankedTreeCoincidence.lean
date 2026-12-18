/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
import all Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-!
# Coincidence of small ranked tree shapes

Under random joining the labeled histories are uniform, but the shapes obtained by forgetting
leaf labels are not. To avoid enumerating the square of the history space, split off the most
recent coalescence. The F matrix of a history is determined by the F matrix of the remaining
history and by how long the first merged lineage stays a single leaf there. Matching pairs on
`m + 2` leaves are then counted from the histories on `m + 1` leaves, grouped by these data.

Source: Disanto and Wiehe, *Exact enumeration of cherries and pitchforks in ranked trees under
the coalescent model*, Proposition 1 and the examples preceding §3.1.2 (p. 10),
[arXiv:1112.1295v3](https://arxiv.org/abs/1112.1295v3).
-/

public section

open MathlibExt.Biology.PopulationGenetics.Coalescent

namespace Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries

/-- For two leaves, both independent histories give the same ranked shape. -/
theorem coincidence_two : coincidence 2 = 1 := by
  rw [coincidence_eq_matchCount 0, show matchCount 0 = 1 by decide +kernel,
    show Fintype.card (RankedHistory (0 + 2)) = 1 by rw [card_rankedHistory]; rfl]
  norm_num

/-- For three leaves, forgetting the labels again gives one ranked shape. -/
theorem coincidence_three : coincidence 3 = 1 := by
  rw [coincidence_eq_matchCount 1, show matchCount 1 = 9 by decide +kernel,
    show Fintype.card (RankedHistory (1 + 2)) = 3 by rw [card_rankedHistory]; rfl]
  norm_num

/-- Two independently generated four-leaf ranked shapes coincide with probability `5/9`,
the sum of the squares of the two shape masses `2/3` and `1/3`. -/
theorem coincidence_four : coincidence 4 = 5 / 9 := by
  rw [coincidence_eq_matchCount 2, show matchCount 2 = 180 by decide +kernel,
    show Fintype.card (RankedHistory (2 + 2)) = 18 by rw [card_rankedHistory]; rfl]
  norm_num

/-- Two independently generated five-leaf ranked shapes coincide with probability `2/9`. -/
theorem coincidence_five : coincidence 5 = 2 / 9 := by
  rw [coincidence_eq_matchCount 3, show matchCount 3 = 7200 by decide +kernel,
    show Fintype.card (RankedHistory (3 + 2)) = 180 by rw [card_rankedHistory]; rfl]
  norm_num

/-- Two independently generated six-leaf ranked shapes coincide with probability `16/225`. -/
theorem coincidence_six : coincidence 6 = 16 / 225 := by
  rw [coincidence_eq_matchCount 4, show matchCount 4 = 518400 by decide +kernel,
    show Fintype.card (RankedHistory (4 + 2)) = 2700 by rw [card_rankedHistory]; rfl]
  norm_num

end Domains.Biology.PopulationGenetics.Coalescent.RankedTreeCherries
