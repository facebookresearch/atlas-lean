/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Consumer.DemandUniqueness
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Nash bargaining: strict quasi-concavity of the Nash product

A wanted statement for two-person bargaining problems whose feasible set is a compact and convex
set in the plane that contains the disagreement point and a pair strictly better than it for
both players. Its hypotheses are explicit binders: the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`) assume instead that every feasible pair is at
least the disagreement point, which need not be feasible.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **The Nash product is strictly quasi-concave where both players gain.** Let $S$ be a compact
convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_{>d} = \{s \in S : s_1 > d_1 \text{ and } s_2 > d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. Then $H$ is strictly
quasi-concave on $S_{>d}$: the set $S_{>d}$ is convex, and $H(ax + by) > \min(H(x), H(y))$ for
all distinct $x, y \in S_{>d}$ and all real numbers $a, b > 0$ with $a + b = 1$.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and proof of Theorem 2.2, part (a), §2.3, p. 13;
PDF pages 22 and 25)][osborne2005bargaining]. The hypotheses are those of Definition 2.1,
and part (a) states that $H$ is strictly quasi-concave on $S_{>d}$. The source does not define
strict quasi-concavity, and it does not prove that $S_{>d}$ is convex. -/
public theorem_wanted strictQuasiconcaveOn_nashProduct {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn {s ∈ S | d.1 < s.1 ∧ d.2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2)

end MathlibExt.GameTheory.NashBargainingSolution
