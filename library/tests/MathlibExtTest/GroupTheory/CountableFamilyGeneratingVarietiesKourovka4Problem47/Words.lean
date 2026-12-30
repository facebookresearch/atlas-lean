/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CountableFamilyGeneratingVarietiesKourovka4Problem47.Words

namespace GroupLawSeparation

example {b : ℕ → F} (hb : b 3 = 1) (h₅ : b 5 = 0) (φ : FreeGroup ℕ →* Witness b) :
    φ (E 5) = 1 := by
  rw [prime_identity hb (show Nat.Prime 5 by decide) (show Odd 5 from ⟨2, rfl⟩), h₅,
    ZMod.val_zero, pow_zero]

example {b : ℕ → F} (hb : b 3 = 1) (h₅ : b 5 = 1) :
    ∃ φ : FreeGroup ℕ →* Witness b, φ (E 5) ≠ 1 := by
  obtain ⟨φ, hφ⟩ := W_not_law hb
  refine ⟨φ, ?_⟩
  rw [prime_identity hb (show Nat.Prime 5 by decide) (show Odd 5 from ⟨2, rfl⟩), h₅,
    show (1 : ZMod 2).val = 1 by decide, pow_one]
  exact hφ

example (φ : FreeGroup ℕ →* Witness (fun _ => 1)) :
    φ (E 9) = φ W ^ (χ (fun _ => 1) 9).val :=
  separation rfl (show Odd 9 from ⟨4, rfl⟩) φ

example {b : ℕ → F} (v w : V) (z y : Q → F) :
    (Witness.mk (b := b) 1 v z * Witness.mk 1 w y).v = v + w := by
  change v + act 1 w = _
  rw [act_one]

end GroupLawSeparation
