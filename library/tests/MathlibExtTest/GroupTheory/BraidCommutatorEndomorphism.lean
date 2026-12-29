/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidCommutatorEndomorphism

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted

-- Five is the least strand count in the statement.
example (φ : commutator (BraidGroup 5) →* commutator (BraidGroup 5)) (hφ : φ ≠ 1) :
    Function.Bijective φ :=
  braidCommutatorEndomorphismAutomorphism_holds 5 (by decide) φ hφ

-- An endomorphism that does not kill one element kills no element but `1`, and is surjective.
example {n : ℕ} (hn : 4 < n) (φ : commutator (BraidGroup n) →* commutator (BraidGroup n))
    {x : commutator (BraidGroup n)} (hx : φ x ≠ 1) (y : commutator (BraidGroup n)) :
    (φ y = 1 → y = 1) ∧ ∃ z, φ z = y := by
  have h := braidCommutatorEndomorphismAutomorphism_holds n hn φ fun h => hx (by rw [h]; rfl)
  exact ⟨fun hy => h.1 (hy.trans (map_one φ).symm), h.2 y⟩
