/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Topology.Defs.Basic

/-!
# Discontinuous group actions

An action of a group on a topological space is discontinuous when every point has a finite
stabilizer and an open neighbourhood that meets none of its translates by the elements outside
that stabilizer.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

/-- **Discontinuous group action.** Let a group $G$ act on a topological space $Y$, and write
$G_y = \{g \in G : g y = y\}$ for the stabilizer of $y \in Y$. The action is discontinuous if, for
every $y \in Y$, the group $G_y$ is finite and there is an open neighbourhood $V$ of $y$ such that
$V \cap g V = \varnothing$ for every $g \in G \setminus G_y$, where $g V = \{g v : v \in V\}$.

Conventions: $G_y$ is `MulAction.stabilizer G y` and $g V$ is the pointwise image `g • V`. The
cited setting is a discrete group acting by homeomorphisms; neither assumption is needed to state
the definition, which uses no topology on $G$ and no continuity of the action.

Source: as defined on the repository page
`graph/roadmap/Geometry/euclidean-geometry/isometries-and-symmetry/discrete-symmetry/`
`crystallographic-groups/wallpaper-and-space-groups/discontinuous-group-action.md`, which credits
[Ronald Brown and Philip J. Higgins, *The fundamental groupoid of the quotient of a Hausdorff
space by a discontinuous action of a discrete group is the orbit groupoid of the induced action*
(§1, Definition 1.3, p. 3)][brownHiggins2002fundamental] (not read; unverified). -/
def IsDiscontinuous (G Y : Type*) [Group G] [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∀ y : Y, Finite (stabilizer G y) ∧
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∀ g : G, g ∉ stabilizer G y → V ∩ g • V = ∅

end MulAction
