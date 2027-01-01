/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EngelElementSimpleGroupKourovka16Problem17

open MathlibExt.GroupTheory.EngelElementSimpleGroupKourovka16Problem17Wanted

-- Recover the existential counterexample with the commutator order and quantifiers explicit.
example : ∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    ∃ g : G, g ≠ 1 ∧ ∀ x : G, ∃ n : ℕ, (fun y => y⁻¹ * g⁻¹ * y * g)^[n] x = 1 := by
  by_contra h
  apply simpleGroupNoNontrivialEngelElement_refuted
  intro G grp simple noncomm g hg
  by_contra ne
  exact h ⟨G, grp, simple, noncomm, g, ne, hg⟩
