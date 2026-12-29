/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Nash bargaining: both players gain at a maximizer of the Nash product

For a set of feasible pairs in the plane that contains a pair strictly better than a point $d$ for
both players, every maximizer of the Nash product among the feasible pairs that are at least $d$
gives both players strictly more than $d$
(`MathlibExt.GameTheory.NashBargainingSolution.fst_lt_fst_and_snd_lt_snd_of_isMaxOn_of_exists_lt`).
The case of a compact convex feasible set containing the disagreement point is
`MathlibExt.GameTheory.NashBargainingSolution.fst_lt_fst_and_snd_lt_snd_of_isMaxOn`.

The hypotheses are explicit binders, not the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`), which assume instead that every feasible pair
is at least the disagreement point.

The proof bounds the maximal Nash product below by that of the strictly better pair.
-/

set_option autoImplicit false

public section

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- **Both players gain strictly at a maximizer of the Nash product, on any feasible set.** Let
$S$ be a set of points of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and
second coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of the plane, and
assume that some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Let
$S_d = \{s \in S : s_1 \ge d_1 \text{ and } s_2 \ge d_2\}$, and let
$H(s) = (s_1 - d_1)(s_2 - d_2)$ for every point $s$ of the plane. If a point $z = (z_1, z_2)$ of
$S_d$ satisfies $H(s) \le H(z)$ for every $s \in S_d$, then $z_1 > d_1$ and $z_2 > d_2$. The set
$S$ need not be compact or convex, and $d$ need not lie in $S$.

Source: Derived here from the [statement that both players gain strictly at a maximizer of the Nash product](https://github.com/facebookresearch/atlas-lean/blob/375620d87b547d005b3c2380b9c382d42b6efbd1/graph/roadmap/GameTheory/cooperative-games/nash-bargaining-solution/maximizers-of-the-nash-product-improve-on-disagreement.md). -/
theorem fst_lt_fst_and_snd_lt_snd_of_isMaxOn_of_exists_lt {S : Set (ℝ × ℝ)} {d : ℝ × ℝ}
    (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) {z : ℝ × ℝ}
    (hz : z ∈ {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2})
    (hmax : IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2))
      {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2} z) :
    d.1 < z.1 ∧ d.2 < z.2 := by
  obtain ⟨s, hs, hs₁, hs₂⟩ := hstrict
  -- The strictly better pair lies in `S_d` and has a positive Nash product, so the maximum does.
  have hpos : 0 < (z.1 - d.1) * (z.2 - d.2) :=
    (mul_pos (sub_pos.mpr hs₁) (sub_pos.mpr hs₂)).trans_le (hmax ⟨hs, hs₁.le, hs₂.le⟩)
  -- Each gain at `z` is nonnegative, and it is not zero, since the product would then vanish.
  obtain ⟨-, hz₁, hz₂⟩ := hz
  refine ⟨lt_of_le_of_ne hz₁ fun h => ?_, lt_of_le_of_ne hz₂ fun h => ?_⟩
  · rw [← h, sub_self, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · rw [← h, sub_self, mul_zero] at hpos
    exact lt_irrefl 0 hpos

-- The compactness, convexity and `d ∈ S` hypotheses are unused: this is
-- `fst_lt_fst_and_snd_lt_snd_of_isMaxOn_of_exists_lt`, which needs only `hstrict`, `hz` and `hmax`.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
theorem fst_lt_fst_and_snd_lt_snd_of_isMaxOn {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2)
    {z : ℝ × ℝ} (hz : z ∈ {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2})
    (hmax : IsMaxOn (fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2))
      {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2} z) :
    d.1 < z.1 ∧ d.2 < z.2 :=
  fst_lt_fst_and_snd_lt_snd_of_isMaxOn_of_exists_lt hstrict hz hmax

end MathlibExt.GameTheory.NashBargainingSolution
