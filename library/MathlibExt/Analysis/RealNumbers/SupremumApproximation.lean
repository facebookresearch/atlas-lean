/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Group.Bounds

/-!
# Approximating a real supremum from below

A nonempty set $S$ of real numbers that is bounded above has elements arbitrarily close to its
supremum $\sup S$: for every real $\varepsilon > 0$, some element of $S$ lies in the half-open
interval $(\sup S - \varepsilon, \sup S]$.

## Main results

* `Real.exists_between_sSup_sub_self`: for a nonempty set `S` of real numbers that is bounded
  above and every real `ε > 0`, some `x ∈ S` satisfies `sSup S - ε < x` and `x ≤ sSup S`.

## References

* [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.2,
  Proposition 1.2.8, p. 33)][lebl2026basic1]
-/

public section

namespace Real

/-- **Elements of a real set close to its supremum.** Let $S$ be a nonempty set of real numbers
that is bounded above, let $\sup S$ be its least upper bound, and let $\varepsilon > 0$ be a
real number. Then some $x \in S$ satisfies $\sup S - \varepsilon < x \le \sup S$.

This is a corollary of `IsLUB.exists_between_sub_self` for the least upper bound $\sup S$.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.2,
Proposition 1.2.8, p. 33, and Exercise 1.2.12, p. 35)][lebl2026basic1]. -/
theorem exists_between_sSup_sub_self {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ S, sSup S - ε < x ∧ x ≤ sSup S := by
  obtain ⟨s, hs⟩ := Real.exists_isLUB hne hbdd
  rw [hs.csSup_eq hne]
  exact hs.exists_between_sub_self hε

end Real
