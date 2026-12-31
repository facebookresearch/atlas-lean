/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinearProgramming
public import MathlibExt.Geometry.MixedIntegerLinearProgramming
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.Extr

/-!
# The LP relaxation bounds a mixed-integer maximum

For a mixed-integer linear program `MathlibExt.Geometry.MixedIntegerLinearProgram`, the statement
below says that a real least upper bound of the objective `LinearProgram.objective` over the
feasible region of the LP relaxation is at least the objective at every mixed-integer feasible
point, and in particular at every maximiser of the objective over those points.

## References

* [S. P. Bradley, A. C. Hax and T. L. Magnanti, *Applied Mathematical Programming*,
  chapter 9][amp1977chapter9] (not read; unverified)
* [J. Orlin, *Integer programming techniques 1: branch and bound*][orlin2013branchandbound]
-/

@[expose] public section

namespace MathlibExt.Geometry.MixedIntegerLinearProgram

/-- **The LP relaxation bounds a mixed-integer maximum.** Let $m$ and $n$ be natural numbers, and
consider a mixed-integer linear program with $m$ variables and $n$ constraints, given by a real
$n \times m$ matrix $A$, a vector $b \in \mathbb{R}^n$, an objective vector $c \in \mathbb{R}^m$
and a set $I$ of coordinates, the coordinates required to be integers. Let
$P = \{x \in \mathbb{R}^m : Ax \le b,\ x \ge 0\}$ be the feasible region of its LP relaxation, the
same program without the integrality requirements, both inequalities holding coordinatewise, and
let $P_I$ be the set of those $x \in P$ whose coordinates $x_i$ with $i \in I$ are all integers.
Write $c^{\mathsf T} x = \sum_{i=1}^{m} c_i x_i$. Let $U$ be a real number that is the least upper
bound in $\mathbb{R}$ of the values $c^{\mathsf T} x$ for $x \in P$: that is,
$c^{\mathsf T} x \le U$ for every $x \in P$, and $U \le V$ for every real number $V$ such that
$c^{\mathsf T} x \le V$ for every $x \in P$. Then the following two statements hold.

1. $c^{\mathsf T} x \le U$ for every $x \in P_I$.
2. If $x^\ast \in P_I$ satisfies $c^{\mathsf T} x \le c^{\mathsf T} x^\ast$ for every
   $x \in P_I$, then $c^{\mathsf T} x^\ast \le U$.

Sources:
- [S. P. Bradley, A. C. Hax and T. L. Magnanti, *Applied Mathematical Programming*, chapter 9
  (§9.5, Basic Procedure, and §9.6)][amp1977chapter9] (not read; unverified).
- [J. Orlin, *Integer programming techniques 1: branch and bound* (slides 24 and
  33)][orlin2013branchandbound], for a maximization program in which every variable is required
  to be an integer, in the form that its optimal value is at most that of its LP relaxation. -/
public theorem relaxation_objective_le_of_isLUB {m n : ℕ}
    (p : MixedIntegerLinearProgram m n) {U : ℝ}
    (hU : IsLUB (p.relaxation.objective '' p.relaxation.feasible) U) :
    (∀ x ∈ p.feasible, p.relaxation.objective x ≤ U) ∧
      ∀ x ∈ p.feasible, IsMaxOn p.relaxation.objective p.feasible x →
        p.relaxation.objective x ≤ U := by
  have hle : ∀ x ∈ p.feasible, p.relaxation.objective x ≤ U :=
    fun x hx ↦ hU.1 ⟨x, p.feasible_subset_relaxation hx, rfl⟩
  exact ⟨hle, fun x hx _ ↦ hle x hx⟩

end MathlibExt.Geometry.MixedIntegerLinearProgram
