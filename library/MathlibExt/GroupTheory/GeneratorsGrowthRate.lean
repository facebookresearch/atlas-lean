/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GroupTheory.GroupGrowth

/-!
# Growth rate of a finite generating family

For a finite generating family `P` of a group, `growthRate P` is the limit superior of
`β_P(n) ^ (1 / n)`, where `β_P(n)` counts the elements of word length at most `n`. The definition
keeps the name it had in the original statement of the branch question, now in
`MathlibExt.GroupTheory.FragmentedRay.Levels`, which re-exports this module.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

/-- **Growth rate of a finite generating family.** Let $P$ be a generating family of a group $G$
indexed by $\{0, \dots, k-1\}$, and let $\beta_P(n)$ be the number of elements of $G$ whose word
length with respect to $P$ is at most $n$, that is, which are products of at most $n$ members of
$P$ and their inverses. The growth rate of $P$ is the real number
$\omega(G, P) = \limsup_{n \to \infty} \beta_P(n)^{1/n}$. -/
noncomputable def growthRate {G : Type*} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) : ℝ :=
  Filter.limsup (fun n : ℕ => (Nat.card {g : G // P.wordLength g ≤ n} : ℝ) ^ ((1 : ℝ) / n))
    Filter.atTop

end MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted
