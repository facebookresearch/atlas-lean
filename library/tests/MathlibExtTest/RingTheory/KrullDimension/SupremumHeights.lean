/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.KrullDimension.SupremumHeights

example (R : Type*) [CommRing R] [Subsingleton R] :
    (⨆ p : {p : Ideal R // p.IsPrime}, (p.1.height : WithBot ℕ∞)) = ⊥ ∧
      (⨆ m : {m : Ideal R // m.IsMaximal}, (m.1.height : WithBot ℕ∞)) = ⊥ := by
  obtain ⟨hp, hm⟩ := ringKrullDim_eq_iSup_prime_and_maximal_height R
  exact ⟨hp.symm.trans ringKrullDim_eq_bot_of_subsingleton,
    hm.symm.trans ringKrullDim_eq_bot_of_subsingleton⟩
