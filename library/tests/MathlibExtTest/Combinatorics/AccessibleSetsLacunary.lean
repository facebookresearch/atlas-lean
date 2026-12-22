/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AccessibleSetsLacunary

open MetaMathlibExt

-- The powers of two and three have different growth factors and share the gap 1.
example : ¬ IsRLarge 2 (⋃ i : Fin 2, Set.range fun k : ℕ ↦ (i.val + 2) ^ k) := by
  apply finite_union_lacunary_not_two_large 2 (by decide)
  intro i
  refine (isLacunarySet_iff _).mpr ⟨fun k ↦ (i.val + 2) ^ k, ?_, rfl⟩
  refine (isLacunary_iff _).mpr ⟨fun k ↦ pow_pos (by omega) k, ((i.val + 2 : ℕ) : ℝ), ?_, ?_⟩
  · exact_mod_cast (show 1 < i.val + 2 by omega)
  · intro k
    simp only [pow_succ', Nat.cast_mul, ge_iff_le, le_refl]
