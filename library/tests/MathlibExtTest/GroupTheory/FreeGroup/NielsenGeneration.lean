/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib
import MathlibExt.GroupTheory.FreeGroup.NielsenGeneration

/-! Tests for Nielsen's generation theorem: members and non-members of the subgroup of signed
permutations, the action of a transvection, and the ranks zero and one. -/

namespace MathlibExtTest.GroupTheory.FreeGroup.NielsenGeneration

open MathlibExt.GroupTheory.NielsenGeneration

-- Exchanging two generators is a signed permutation.
example : (FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1) : MulAut (FreeGroup (Fin 2))) ∈
    signedPerm (Fin 2) :=
  fun i => ⟨Equiv.swap 0 1 i, .inl (by simp)⟩

-- A transvection of two different generators is not a signed permutation.
example : transvection (0 : Fin 2) 1 1 0 ∉ signedPerm (Fin 2) := by
  intro h
  obtain ⟨j, hj | hj⟩ := h 0 <;>
    · rw [transvection_self (by decide)] at hj
      have := congrArg (List.length ∘ FreeGroup.toWord) hj
      simp [FreeGroup.toWord_mul, FreeGroup.toWord_inv, FreeGroup.reduce] at this

-- A transvection multiplies one generator and fixes the others.
example : transvection (0 : Fin 3) 1 0 (-1) (.of 0) = .of 0 * (.of 1)⁻¹ ∧
    transvection (0 : Fin 3) 1 0 (-1) (.of 1) = .of 1 ∧
    transvection (0 : Fin 3) 1 0 (-1) (.of 2) = .of 2 := by
  refine ⟨?_, transvection_of_ne (by decide) _ _ _, transvection_of_ne (by decide) _ _ _⟩
  rw [transvection_self (by decide)]; simp

-- In rank zero and one there are no transvections, so every automorphism is a signed permutation.
example {n : ℕ} (hn : n ≤ 1) : signedPerm (Fin n) = ⊤ := by
  have h : transvections (Fin n) = ∅ := by
    ext τ
    simp only [transvections, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hij, -⟩
    exact hij (Fin.ext (by omega))
  rw [← closure_transvections_union_signedPerm, h, Set.empty_union, Subgroup.closure_eq]

end MathlibExtTest.GroupTheory.FreeGroup.NielsenGeneration
