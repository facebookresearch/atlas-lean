/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Nash bargaining: the feasible pairs above the disagreement point

For a two-person bargaining problem whose feasible set is a compact and convex set in the plane
that contains the disagreement point and a pair strictly better than it for both players, the
feasible pairs that are at least the disagreement point in both coordinates form a compact set.
Only the compactness of the feasible set is used, through Mathlib's `IsCompact.inter_right`. The
hypotheses are explicit binders: the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`) assume instead that every feasible pair is at
least the disagreement point, which need not be feasible.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

-- The convexity, `d ∈ S` and strict-pair hypotheses are unused: for any compact `S` and any `d`,
-- the conclusion is Mathlib's `IsCompact.inter_right` with a closed quadrant.
set_option linter.unusedVariables false in
/-- **The feasible pairs above the disagreement point form a compact set.** Let $S$ be a compact
convex subset of the plane $\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second
coordinates of a point $s$ of the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that
some $s \in S$ satisfies $s_1 > d_1$ and $s_2 > d_2$. Then the set
$S_d = \{s \in S : s_1 \ge d_1 \text{ and } s_2 \ge d_2\}$ is compact.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and proof of Theorem 2.2, part (a), §2.3, p. 13;
PDF pages 22 and 25)][osborne2005bargaining]. The hypotheses are those of Definition 2.1,
and part (a) states that $S_d$ is compact. -/
@[nolint unusedArguments]
public theorem isCompact_feasible_ge_disagreement {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    IsCompact {s ∈ S | d.1 ≤ s.1 ∧ d.2 ≤ s.2} :=
  hS.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const continuous_snd))

end MathlibExt.GameTheory.NashBargainingSolution
