/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Interval.Set.Defs

namespace WantedExt.MeasureTheory.UncountableIntervalWanted

/-- **Uncountability of nontrivial real intervals.** If $I \subseteq \mathbb R$ contains
all points between any two of its members and contains two distinct points, then $I$ is
uncountable.

Source: The mathlib Community, *mathlib4* (revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
`Set.OrdConnected.out` for interval containment and `Cardinal.Real.Icc_countable_iff` for
countability of closed real intervals. -/
theorem_wanted not_countable_of_ordConnected_of_nontrivial {I : Set ℝ} (hI : I.OrdConnected)
    (hnt : I.Nontrivial) : ¬ I.Countable

end WantedExt.MeasureTheory.UncountableIntervalWanted
