/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PiPiPrimeDirectDecompositionKourovka2Problem13

open MathlibExt.GroupTheory.PiPiPrimeDirectDecompositionKourovka2Problem13Wanted

-- Recover a periodic counterexample with the required elementwise commutativity.
example : ∃ (π : Set ℕ) (G : Type) (_ : Group G), IsMulTorsion G ∧
    (∀ x y : G, IsPiElement π x → IsPiElement πᶜ y → x * y = y * x) ∧
    ¬ ∃ P Q : Subgroup G, IsMaximalPiSubgroup π P ∧ IsMaximalPiSubgroup πᶜ Q ∧ P ⊓ Q = ⊥ ∧
      P ⊔ Q = ⊤ ∧ ∀ x ∈ P, ∀ y ∈ Q, x * y = y * x := by
  by_contra h
  apply piPiPrimeDirectDecomposition_refuted
  intro π G inst ht hc
  exact Classical.byContradiction fun hn => h ⟨π, G, inst, ht, hc, hn⟩
