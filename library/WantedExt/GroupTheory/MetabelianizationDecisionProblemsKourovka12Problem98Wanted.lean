/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Word and conjugacy problems for `F/R` and `F/[R, R]` (Kourovka Notebook Problem 12.98)

Kourovka Notebook, Archive of Solved Problems, Problem 12.98 (V. E. Shpil'rain): let `F` be a free
group of finite rank and `R` a recursively defined normal subgroup. Is it true that (a) the word
problem for `F/R` is soluble if and only if it is soluble for `F/[R, R]`; (b) the conjugacy problem
for `F/R` is soluble if and only if it is soluble for `F/[R, R]`; (c) the conjugacy problem for
`F/[R, R]` is soluble if the word problem is soluble for `F/[R, R]`?

Proved targets (`conjugacyProblemIffMetabelianization_refuted`) are re-exported via the
module header above.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98
public import MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98ConjugacyProblemIffMetabelianizationRefuted

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 12.98 (V. E.
Shpil'rain). UnsolvedMath record UM-00700915 (`KOU-12.98`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Words over `F = F(x₀, …, x_{n-1})` are coded as `List (Fin n × Bool)`, as in
`WordProblemSolvableShared`. A recursively defined normal subgroup is a recursively enumerable one
(so `F ⧸ R` is recursively presented). The word problem for `F ⧸ N` is decidability of membership in
`N`; the conjugacy problem is decidability of `∃ u, u w u⁻¹ v⁻¹ ∈ N`, which is conjugacy in `F ⧸ N`
for normal `N`. The decision-problem definitions and the proof of part (a) are in
`MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98`.
-/

end MathlibExt.GroupTheory.MetabelianizationDecisionProblemsKourovka12Problem98Wanted
