/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.FrobeniusPowCardAutomorphism

/-!
# Tests for the `q`-th power map of a finite extension of `𝔽_q`

The automorphism is surjective, and an element fixed by `t ↦ t ^ q` comes from `𝔽_q`.
-/

namespace MathlibExtTest.FieldTheory.Finite.FrobeniusPowCardAutomorphism

open MetaMathlibExt

example (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (s : L) : ∃ t : L, t ^ Fintype.card K = s := by
  obtain ⟨σ, hσ⟩ := (pow_card_ringEquiv_and_fixed_iff K L).1
  exact ⟨σ.symm s, by rw [← hσ, RingEquiv.apply_symm_apply]⟩

example (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (t : L) (ht : t ^ Fintype.card K = t) : ∃ k : K, algebraMap K L k = t :=
  ((pow_card_ringEquiv_and_fixed_iff K L).2 t).1 ht

end MathlibExtTest.FieldTheory.Finite.FrobeniusPowCardAutomorphism
