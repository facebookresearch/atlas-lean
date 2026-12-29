/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Combinatorics.EquiangularLinesFixedAngleWanted

open scoped RealInnerProductSpace

namespace MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle

/-- **The cosine at equality in Gerzon's bound.** For $d \ge 2$, choose a unit vector on each
of $d(d+1)/2$ distinct lines through the origin in $\mathbb{R}^d$. Suppose that the absolute
inner product of any two different representatives has the same value $\alpha \in [0,1)$.
Then every such pair $v,w$ satisfies $|\langle v,w\rangle| = 1/\sqrt{d+2}$.

Source: The Lemmens–Seidel equality condition as reported in [I. Balla,
*Equiangular lines via matrix projection* (§1, p. 1, and §1.2, pp. 3–4, first paragraph
on p. 4)][balla2025equiangular]. -/
public theorem_wanted EquiangularLines.common_angle_at_gerzon_bound :
    ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, α ∈ Set.Ico 0 1 → ∀ E : EquiangularLines α d,
      E.carrier.ncard = d * (d + 1) / 2 →
        E.carrier.Pairwise fun v w => |⟪v, w⟫| = 1 / Real.sqrt ((d : ℝ) + 2)

end MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle
