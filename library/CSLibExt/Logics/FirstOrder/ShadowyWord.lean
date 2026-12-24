/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Defs

/-!
# Shadowy words

A position in a finite word carries a set of letters, not necessarily a finite set.
Only membership of the two markers matters for shadowiness.
-/

@[expose] public section

namespace Cslib.Logic.FOL

/-- **Shadowy words.** Let $AP$ be a countably infinite alphabet and let $w$ assign a subset
of $AP$ to each of $n$ positions numbered from zero. The word is shadowy for markers $W,S$
in $AP$ if they are distinct, $n$ is positive and even, and $W$ occurs exactly at the even
positions and $S$ exactly at the odd positions. Other letters may occur anywhere. The
cardinality assumptions specify the alphabet, but the marker test does not use them.

Source: [B. Bednarczyk and J. Michaliszyn, *“Most of” leads to undecidability: Failure of
adding frequencies to LTL* (FoSSaCS 2021, arXiv:2007.01233v4, §2.1 and Definition 3.1)
(not read; unverified)][bednarczyk2021most]. -/
def IsShadowy {AP : Type*} [_countable : Countable AP] [_infinite : Infinite AP]
    (W S : AP) {n : ℕ} (w : Fin n → Set AP) : Prop :=
  W ≠ S ∧ 0 < n ∧ n % 2 = 0 ∧
    ∀ i, (W ∈ w i ↔ i.val % 2 = 0) ∧ (S ∈ w i ↔ i.val % 2 = 1)

end Cslib.Logic.FOL
