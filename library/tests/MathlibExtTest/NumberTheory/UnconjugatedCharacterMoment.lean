/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnconjugatedCharacterMoment

open DirichletCharacter

#print axioms unconjugated_shifted_moment

example {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (h : χ^2 ≠ 1) :
    ∑ x : ZMod p, χ x ^ 2 = 0 := by
  simpa using (unconjugated_shifted_moment χ h {0}).1
