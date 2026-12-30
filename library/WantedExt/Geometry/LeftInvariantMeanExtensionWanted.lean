/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.LeftInvariantMeanQuotient
public import MathlibExt.GroupTheory.LeftInvariantMeanSubgroup

/-!
# Left-invariant means and group extensions
-/

@[expose] public section

namespace WantedExt.Geometry.LeftInvariantMeanExtensionWanted

/-- **Left-invariant means and group extensions.** Let $G$ be a group and $N$ a normal subgroup.
Then $G$ admits a left-invariant mean if and only if both $N$ and $G/N$ admit left-invariant
means. A left-invariant mean on a group $H$ is a positive real linear functional $m$ on its
bounded real functions satisfying $m(1)=1$ and $m(x\mapsto f(h^{-1}x))=m(f)$ for every $h\in H$
and every bounded real function $f$; each group is regarded as discrete.

Source: Clara Löh, *Group Cohomology*, Universität Regensburg, July 30, 2019,
Proposition 2.1.16(3), p. 74,
https://loeh.app.uni-regensburg.de/teaching/grouphom_ss19/lecture_notes.pdf. -/
theorem_wanted nonempty_leftInvariantMean_iff_subgroup_quotient
    (G : Type*) [Group G] (N : Subgroup G) [N.Normal] :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) ↔
      Nonempty (MetaMathlibExt.LeftInvariantMean N) ∧
        Nonempty (MetaMathlibExt.LeftInvariantMean (G ⧸ N))

end WantedExt.Geometry.LeftInvariantMeanExtensionWanted
