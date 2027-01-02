/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26

/-!
# The existential form of the counterexample to Kourovka 3.26
-/

open MathlibExt.GroupTheory.ExponentNilpotentLengthKourovka3Problem26Wanted

example : ∃ (p q α β : ℕ) (G : Type) (_ : Group G) (_ : Finite G),
    p.Prime ∧ q.Prime ∧ Monoid.exponent G ∣ p ^ α * q ^ β ∧ ¬ NilpotentLengthLE G (α + β) := by
  by_contra h
  apply exponentBoundsNilpotentLength_refuted
  intro p q α β G inst hfin hp hq he
  by_contra hn
  exact h ⟨p, q, α, β, G, inst, hfin, hp, hq, he, hn⟩
