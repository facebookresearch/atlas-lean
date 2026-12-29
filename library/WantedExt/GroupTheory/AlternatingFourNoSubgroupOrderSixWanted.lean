/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

namespace WantedExt.GroupTheory.AlternatingFourNoSubgroupOrderSixWanted

/--
**The alternating group of degree four has no subgroup of order six.** Every subgroup $H$ of
the alternating group $A_4$ on $\{0, 1, 2, 3\}$ satisfies $|H| \ne 6$.

Source: Thomas W. Judson, *Abstract Algebra: Theory and Applications*, edition dated
August 4, 2026, Chapter 6, Proposition 6.2.7, p. 80.
-/
public theorem_wanted alternatingGroup_four_subgroup_card_ne_six
    (H : Subgroup (alternatingGroup (Fin 4))) : Nat.card H ≠ 6

end WantedExt.GroupTheory.AlternatingFourNoSubgroupOrderSixWanted
