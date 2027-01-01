/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-!
# Nash bargaining: continuity of the Nash product

For a disagreement point $d$ in the plane, the Nash product $H(s) = (s_1 - d_1)(s_2 - d_2)$ is
continuous on $\mathbb{R}^2$ (`continuous_sub_mul_sub`). `continuous_nashProduct` states this for
the two-person bargaining problems whose feasible set is a compact convex set in the plane that
contains the disagreement point and a pair strictly better than it for both players. Its
hypotheses are explicit binders: the library's bargaining problems
(`MathlibExt.GameTheory.NashBargaining.Problem`) assume instead that every feasible pair is at
least the disagreement point, which need not be feasible.

## Implementation notes

The proof of `continuous_nashProduct` uses none of its hypotheses on $S$ and $d$: $H$ is
continuous for every point $d$ of the plane (`continuous_sub_mul_sub`). The theorem keeps them,
with the unused-variable and unused-argument linters switched off for it.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GameTheory.NashBargainingSolution

/-- For every point $d = (d_1, d_2)$ of the plane, the function
$H \colon \mathbb{R}^2 \to \mathbb{R}$ given by $H(s) = (s_1 - d_1)(s_2 - d_2)$ is continuous. -/
theorem continuous_sub_mul_sub (d : ℝ × ℝ) :
    Continuous fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) := by
  fun_prop

set_option linter.unusedVariables false in
/-- **The Nash product is continuous.** Let $S$ be a compact convex subset of the plane
$\mathbb{R}^2$, and write $s_1$ and $s_2$ for the first and second coordinates of a point $s$ of
the plane. Let $d = (d_1, d_2)$ be a point of $S$, and assume that some $s \in S$ satisfies
$s_1 > d_1$ and $s_2 > d_2$. Then the function $H \colon \mathbb{R}^2 \to \mathbb{R}$ given by
$H(s) = (s_1 - d_1)(s_2 - d_2)$ is continuous.

Source: [M. J. Osborne and A. Rubinstein, *Bargaining and Markets* (authors' reprint of
23 February 2005: Definition 2.1, §2.1, p. 10, and proof of Theorem 2.2, part (a), §2.3, p. 13;
PDF pages 22 and 25)][osborne2005bargaining]. The hypotheses are those of Definition 2.1,
and part (a) states that $H$ is continuous. -/
@[nolint unusedArguments]
theorem continuous_nashProduct {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hconv : Convex ℝ S) {d : ℝ × ℝ} (hd : d ∈ S) (hstrict : ∃ s ∈ S, d.1 < s.1 ∧ d.2 < s.2) :
    Continuous fun s : ℝ × ℝ ↦ (s.1 - d.1) * (s.2 - d.2) :=
  continuous_sub_mul_sub d

end MathlibExt.GameTheory.NashBargainingSolution
