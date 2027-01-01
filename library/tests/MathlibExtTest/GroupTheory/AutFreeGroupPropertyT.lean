/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutFreeGroupPropertyT

/-! Tests for property (T) of the automorphism groups of free groups: the smallest rank covered, and
finite generation as a consequence. -/

namespace MathlibExtTest.GroupTheory.AutFreeGroupPropertyT

open MathlibExt.GroupTheory.OnPropertyTWanted OnPropertyT

-- Rank six is covered.
example : PropertyT (MulAut (FreeGroup (Fin 6))) := theorem_1 6 le_rfl

-- The generating set in property (T) shows that the group is finitely generated.
example (n : ℕ) : Group.FG (MulAut (FreeGroup (Fin (n + 6)))) := by
  obtain ⟨S, -, hS, -⟩ := theorem_1 (n + 6) (by omega)
  exact Group.fg_iff.mpr ⟨S, hS, S.finite_toSet⟩

end MathlibExtTest.GroupTheory.AutFreeGroupPropertyT
