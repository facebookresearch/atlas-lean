/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import Mathlib.Computability.RE
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.TheoryOfComputation.PiTwoInfinitelyManyWanted

/-- **Normal form of $\Pi^0_2$ sets by infinitely many stages.** A set $A \subseteq \mathbb{N}$
is in the class $\Pi^0_2$ of the arithmetical hierarchy if and only if there is a computable
predicate $P$ on $\mathbb{N}^2$ such that, for every $x \in \mathbb{N}$, $x$ is in $A$ if and
only if $P(s, x)$ holds for infinitely many $s \in \mathbb{N}$.

Source: Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773,
University of Wisconsin–Madison, version of December 3, 2008, Lemma 39.1 (with Definition 36.1
for the notation $\exists^\infty$). -/
public theorem_wanted pi_two_iff_infinitely_many {A : ℕ → Prop} :
    Cslib.Decidability.IsPi 2 A ↔
      ∃ P : ℕ × ℕ → Prop, ComputablePred P ∧
        ∀ x, A x ↔ ∃ᶠ s in Filter.atTop, P (s, x)

end WantedExt.TheoryOfComputation.PiTwoInfinitelyManyWanted
