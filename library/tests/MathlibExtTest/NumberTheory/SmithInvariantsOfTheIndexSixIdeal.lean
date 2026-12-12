/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmithInvariantsOfTheIndexSixIdeal

open MetaMathlibExt

example : ∃ I : Ideal (Zsqrtd 10),
    Nonempty (((Zsqrtd 10) ⧸ I ^ 2) ≃+ ZMod 2 × ZMod 18) := by
  obtain ⟨_, _, h⟩ := smith_invariants_of_the_powers_of_conrads_index_six_ideal
  exact ⟨_, h 2⟩
