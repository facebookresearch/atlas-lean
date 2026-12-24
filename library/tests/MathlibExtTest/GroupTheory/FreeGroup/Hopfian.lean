/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.Hopfian

/-!
# Tests for the Hopf property of free groups

The free group on two generators: every surjective endomorphism is injective and comes from an
automorphism. The free group on the natural numbers, with its canonical basis: the shift that
sends the generator `0` to `1` and the generator `n + 1` to the generator `n` is surjective and
not injective.
-/

namespace MathlibExtTest.GroupTheory.FreeGroup.Hopfian

open Function _root_.IsFreeGroup

-- Every surjective endomorphism of the free group on two generators is injective.
example (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (hf : Surjective f) : Injective f :=
  (injective_of_surjective_of_fg_and_shift_not_injective.1 _ f hf).1

-- It is the underlying homomorphism of an automorphism.
example (f : FreeGroup (Fin 2) →* FreeGroup (Fin 2)) (hf : Surjective f) :
    ∃ e : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2), e.toMonoidHom = f :=
  (injective_of_surjective_of_fg_and_shift_not_injective.1 _ f hf).2

/-- The shift of the free group on the natural numbers: the generator `0` goes to `1` and the
generator `n + 1` to the generator `n`. -/
def shift : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun n => if n = 0 then 1 else FreeGroup.of (n - 1)

theorem shift_of_zero : shift (FreeGroup.of 0) = 1 := by
  simp [shift]

theorem shift_of_succ (i : ℕ) : shift (FreeGroup.of (i + 1)) = FreeGroup.of i := by
  simp [shift]

-- The shift is surjective and not injective.
example : Surjective shift ∧ ¬ Injective shift :=
  (injective_of_surjective_of_fg_and_shift_not_injective.2 _ (FreeGroupBasis.ofFreeGroup ℕ)).2
    shift (by simpa using shift_of_zero) fun i => by simpa using shift_of_succ i

end MathlibExtTest.GroupTheory.FreeGroup.Hopfian
