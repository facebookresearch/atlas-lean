/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.RelClasses
public import MathlibExt.Order.StrictTotalOrder

/-!
# The least-upper-bound property

The least-upper-bound property of a set with a strict total order: every nonempty subset that has
an upper bound has a least upper bound.

## References

* [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1, Definitions 1.1.1
  to 1.1.3, pp. 23–24)][lebl2026basic1]
-/

@[expose] public section

namespace MathlibExt.Order.StrictTotalOrder

variable {α : Type*}

/-- **The least-upper-bound property.** Let $S$ be a set with a strict total order $<$, and write
$x \le y$ when $x = y$ or $x < y$. An upper bound of a subset $A \subseteq S$ is an element
$b \in S$ with $a \le b$ for every $a \in A$, and a least upper bound of $A$ is an upper bound $s$
of $A$ with $s \le b$ for every upper bound $b$ of $A$. The set $S$ has the least-upper-bound
property if for every nonempty $A \subseteq S$ having an upper bound in $S$, some element of $S$
is a least upper bound of $A$.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1, Definition
1.1.3, p. 24)][lebl2026basic1], for an ordered set in the sense of its Definition 1.1.1 (p. 23):
a relation $<$ that is transitive and satisfies trichotomy, with $x \le y$ meaning $x < y$ or
$x = y$, and with upper bounds and least upper bounds as in its Definition 1.1.2 (pp. 23–24). -/
def HasLeastUpperBoundProperty (T : StrictTotalOrder α) : Prop :=
  letI := partialOrderOfSO T.lt
  ∀ A : Set α, A.Nonempty → BddAbove A → ∃ s, IsLUB A s

end MathlibExt.Order.StrictTotalOrder
