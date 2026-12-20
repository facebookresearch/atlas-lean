/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Nash bargaining: both players gain at a maximizer of the Nash product

A wanted statement for two-person bargaining problems whose feasible set is a compact and convex
set in the plane that contains the disagreement point and a pair strictly better than it for
both players. Its hypotheses are explicit binders: the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`) assume instead that every feasible pair is at
least the disagreement point, which need not be feasible.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **At a maximizer of the Nash product both players gain strictly.** Let $S$ be a compact convex
subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_d = \{s \in S : s_1 \ge d_1 \text{ and } s_2 \ge d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. If a point $z = (z_1, z_2)$ of
$S_d$ satisfies $H(s) \le H(z)$ for every $s \in S_d$, then $z_1 > d_1$ and $z_2 > d_2$.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and Theorem 2.2 with parts (a) and (c) of its
proof, §2.3, pp. 13–14; PDF pages 22, 25 and 26)][osborne2005bargaining]. The hypotheses are
those of Definition 2.1. Step 1 of part (c) states the conclusion for the maximizer of $H$ on
$S_d$ given by (2.1), which part (a) shows to exist and to be unique. -/
public theorem_wanted fst_lt_fst_and_snd_lt_snd_of_isMaxOn {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2)
    {z : ℝ × ℝ} (hz : z ∈ {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2})
    (hmax : IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2))
      {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2} z) :
    d.1 < z.1 ∧ d.2 < z.2

end MathlibExt.GameTheory.NashBargainingSolution
