/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted

@[expose] public section

namespace WantedExt.Geometry.DenseObstructionWanted

open MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted (Plane lineThrough)

/-- **A dense obstruction to straightedge construction.** Fix a finite marked set
$P \subseteq \mathbb R^2$, a circle $\Gamma$ of positive radius, and a target point $a$.
With no initial lines, a set $\Sigma \subseteq \mathbb R^2$ is a dense obstruction for $a$
if and only if it meets every nonempty open disk, contains $P$, omits $a$, and satisfies
two intersection conditions. Consider the lines through pairs of distinct points of $\Sigma$.
The intersection point of any two distinct nonparallel such lines belongs to $\Sigma$.
For every such line $L$, every point of $L \cap \Gamma$ belongs to $\Sigma$, including
the point of tangency when $L$ is tangent to $\Gamma$.

Source: Arseniy Akopyan and Roman Fedorov, *Two circles and only a straightedge*,
Proceedings of the American Mathematical Society 147 (2019), 91–102;
locations in arXiv:1709.02562v2, §2, Definition 4. -/
def_wanted denseObstruction (P : Finset Plane) (center : Plane)
    (radius : {r : ℝ // 0 < r}) (a : Plane) :
    {isObstruction : Set Plane → Prop //
      ∀ S : Set Plane,
        let lines : Set (Set Plane) :=
          {L | ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L = lineThrough p (q - p)}
        isObstruction S ↔
          Dense S ∧ (P : Set Plane) ⊆ S ∧ a ∉ S ∧
            (∀ L ∈ lines, ∀ M ∈ lines, L ≠ M → L ∩ M ⊆ S) ∧
            (∀ L ∈ lines, L ∩ Metric.sphere center radius.val ⊆ S)}

end WantedExt.Geometry.DenseObstructionWanted
