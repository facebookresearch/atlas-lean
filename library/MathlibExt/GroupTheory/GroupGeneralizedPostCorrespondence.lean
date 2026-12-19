/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Generalized Post correspondence for groups

An instance has a nonempty finite sequence of pairs in a group and two constants
on each side. Each sequence of components gives a homomorphism out of the same
free group. A solution is a word whose two evaluations, with their respective
prefix and suffix constants, agree. The word may use inverse letters and may
be the identity.

These predicates take group elements as input: a finite generating set and an
encoding of elements are relevant to the decision problem, but not to whether
an algebraic instance has a solution.

## Reference

* A. Myasnikov, A. Nikolaev and A. Ushakov, *The Post correspondence problem in
  groups*, Journal of Group Theory 17 (2014), 991–1008, §2.2
  ([arXiv:1310.5246v2](https://arxiv.org/abs/1310.5246v2)).
-/

@[expose] public section

namespace GroupGeneralizedPostCorrespondence

variable {G : Type*} [Group G] {n : ℕ}

/-- A word `w` solves the instance if
`leftPrefix * leftValue * leftSuffix = rightPrefix * rightValue * rightSuffix`,
where `leftValue = FreeGroup.lift left w` and `rightValue = FreeGroup.lift right w` are
its images under the homomorphisms sending the `i`-th letter to `left i` and `right i`,
respectively. The alphabet has `n + 1` letters, so the input family is nonempty. -/
def IsSolution (left right : Fin (n + 1) → G)
    (leftPrefix leftSuffix rightPrefix rightSuffix : G) (w : FreeGroup (Fin (n + 1))) : Prop :=
  leftPrefix * FreeGroup.lift left w * leftSuffix =
    rightPrefix * FreeGroup.lift right w * rightSuffix

/-- A generalized Post correspondence instance is solvable if some signed word `w`, possibly
the identity, satisfies `IsSolution`. This means
`leftPrefix * leftValue * leftSuffix = rightPrefix * rightValue * rightSuffix`, where
`leftValue = FreeGroup.lift left w` and `rightValue = FreeGroup.lift right w`. -/
def Solvable (left right : Fin (n + 1) → G)
    (leftPrefix leftSuffix rightPrefix rightSuffix : G) : Prop :=
  ∃ w : FreeGroup (Fin (n + 1)),
    IsSolution left right leftPrefix leftSuffix rightPrefix rightSuffix w

end GroupGeneralizedPostCorrespondence
