/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqIntegerGroupDeterminantsC4Sq
import Mathlib.Tactic.NormNum

/-!
# Tests for the classification of integer group determinants of `C₄ × C₄`
-/

namespace MetaMathlibExt

example (z : ℤ) (hz : z ∈ c4SqExceptionalSet) : z % 16 = 9 := by
  obtain ⟨m, hm⟩ := integerGroupDeterminants_c4Sq.1.le hz
  omega

example : ∃ z : ℤ, z % 16 = 9 ∧ z ∉ c4SqExceptionalSet := by
  classical
  obtain ⟨z, hz, hn⟩ := Set.exists_of_ssubset integerGroupDeterminants_c4Sq.1
  obtain ⟨m, hm⟩ := hz
  exact ⟨z, by omega, hn⟩

example : (33 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact Or.inl (Or.inl (Or.inl ⟨2, by norm_num⟩))

example : (491520 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact Or.inl (Or.inl (Or.inr ⟨5, five_thirteen_mem_primesFiveModEight.1, 1, by norm_num⟩))

example : (-65536 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  exact Or.inl (Or.inr ⟨-1, by norm_num⟩)

example : (-375 : ℤ) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  rw [integerGroupDeterminants_c4Sq.2]
  have hp : 8 * (1 : ℤ) - 3 ∈ primesFiveModEight := five_thirteen_mem_primesFiveModEight.1
  exact Or.inr ⟨0, 1, 1, 1, hp, hp, hp, by decide, by norm_num⟩

end MetaMathlibExt
