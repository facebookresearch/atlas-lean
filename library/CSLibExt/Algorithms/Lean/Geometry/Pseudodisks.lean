/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pseudodisks

A finite family of convex sets in the plane is a family of pseudodisks when, for any two of
its members, removing either one from the other leaves a connected set.

## References

* [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 34, "The Union of Pseudodisks",
  pp. 203–204)][mount2020cmsc754]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

/-- **Pseudodisks.** A family $o_0, \dots, o_{n-1}$ of subsets of the plane, written `ℝ × ℝ`
with its usual topology, is a *family of pseudodisks* when every $o_i$ is convex and, for all
indices $i \ne j$, the set difference $o_i \setminus o_j$ is connected. Both orders of each
pair of indices are included, so both differences $o_i \setminus o_j$ and $o_j \setminus o_i$
are connected. The source calls a pair of members for which this fails a pair with a
*crossing intersection*.

Connectedness is `IsPreconnected`, so the empty set counts as connected: this is this
definition's convention, a case the source does not discuss. Hence a pair with
$o_i \subseteq o_j$ only asks that $o_j \setminus o_i$ be connected, and two members that are
equal as sets impose no condition on each other. The family is indexed from $0$ rather than
from $1$, and may be empty ($n = 0$); a family with at most one member is a family of
pseudodisks exactly when its members are convex.

Source: [D. M. Mount, *CMSC 754: Computational Geometry* (Lecture 34, "The Union of
Pseudodisks", pp. 203–204, Fig. 181)][mount2020cmsc754], which defines pseudodisks for a
finite set of convex objects in the plane. -/
def IsPseudodiskFamily {n : ℕ} (o : Fin n → Set (ℝ × ℝ)) : Prop :=
  (∀ i, Convex ℝ (o i)) ∧ ∀ i j, i ≠ j → IsPreconnected (o i \ o j)

end Cslib.Algorithms.Lean.Geometry
