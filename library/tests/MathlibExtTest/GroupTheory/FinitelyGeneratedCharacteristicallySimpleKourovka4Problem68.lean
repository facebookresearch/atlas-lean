/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyGeneratedCharacteristicallySimpleKourovka4Problem68

/-!
# Consequences of the characteristically simple group construction
-/

open MathlibExt.GroupTheory.FinitelyGeneratedCharacteristicallySimpleKourovka4Problem68Wanted

-- The group has a proper nontrivial normal subgroup moved by an automorphism.
example : ∃ (K : Type) (_ : Group K), Infinite K ∧
    (∃ s : Set K, s.Finite ∧ Subgroup.closure s = ⊤) ∧
    ∃ N : Subgroup K, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ ∃ e : K ≃* K, N.map e.toMonoidHom ≠ N := by
  obtain ⟨K, inst, fg, hi, ⟨hnt, hc⟩, hp⟩ := existsFGCharacteristicallySimpleNotSimplePower_holds
  obtain ⟨s, hs, hf⟩ := Group.fg_iff.mp fg
  refine ⟨K, inst, hi, ⟨s, hf, hs⟩, ?_⟩
  have hn : ¬IsSimpleGroup K := by
    intro h
    exact (hp K h Unit).false (MulEquiv.funUnique Unit K).symm
  rw [isSimpleGroup_iff] at hn
  push Not at hn
  obtain ⟨N, hN, hb, ht⟩ := hn hnt
  refine ⟨N, hN, hb, ht, ?_⟩
  by_contra! h
  exact (hc N (Subgroup.characteristic_iff_map_eq.mpr h)).elim hb ht
