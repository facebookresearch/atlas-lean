/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Levels
public import MathlibExt.GroupTheory.FragmentedRay.Normal
public import MathlibExt.GroupTheory.FragmentedRay.Codes

/-!
# A just infinite non-branch group of intermediate growth

The example here is not claimed to be simple. Its nontrivial normal subgroups contain a common
nonidentity element, which suffices to exclude faithful actions on the trees in the question.
-/

public section
namespace MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted
open FragmentedRay

/--
**Just infinite groups of intermediate growth need not be branch groups.** It is not the case
that every finitely generated just infinite group of intermediate growth is a branch group.

Nekrashevych constructed infinite finitely generated simple groups of intermediate growth.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, Archive of Solved Problems, Problem 15.17 (L.
Bartholdi, R. I. Grigorchuk, Z. Šunić); resolution: V. Nekrashevych, Palindromic subshifts and
simple periodic groups of intermediate growth, Ann. of Math. (2) 187 (2018), no. 3, 667-719,
abstract (infinite finitely generated periodic groups of intermediate growth, among them the first
simple groups of intermediate growth); Kourovka Archive, Problem 15.17 (answer: No, not every; there
exist simple finitely generated groups of intermediate growth; the Archive prints the volume as 87),
https://arxiv.org/abs/1601.01033.
-/
public theorem justInfiniteIntermediateGrowthIsBranch_refuted :
    ¬ justInfiniteIntermediateGrowthIsBranch := by
  have : Infinite rayGroup := infinite_group
  have hj : IsJustInfinite rayGroup := ⟨infinite_group, fun _ _ h => (normal h).2⟩
  have hi : HasIntermediateGrowth rayGroup := by
    refine ⟨family.fg, fun _ P => ⟨(rate_eq_one P).le, ?_⟩⟩
    exact fun h => not_polynomial ((P.hasPolynomialGrowth_iff family).mp h)
  intro h
  exact not_branch_of_common witness witness_ne (fun _ _ hN => (normal hN).1)
    (h rayGroup family.fg hj hi)

end MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted
