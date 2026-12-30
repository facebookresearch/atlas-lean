/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.ThreeLetterTransitiveSubgroups
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Tactic.FinCases

/-! # Tests for transitivity on three letters -/

open Equiv MulAction

/-- The cyclic shift generates exactly the even permutations of the three letters. -/
example : Subgroup.zpowers (finRotate 3) = alternatingGroup (Fin 3) := by
  let H := Subgroup.zpowers (finRotate 3)
  have : IsPretransitive H (Fin 3) := by
    rw [isPretransitive_iff_base (0 : Fin 3)]
    intro i
    refine ⟨⟨_, Subgroup.npow_mem_zpowers (finRotate 3) i.val⟩, ?_⟩
    change (finRotate 3 ^ i.val) 0 = i
    fin_cases i <;> decide
  have heven : H ≤ alternatingGroup (Fin 3) :=
    Subgroup.zpowers_le.mpr (Perm.finRotate_bit1_mem_alternatingGroup (n := 1))
  exact (ThreeLetters.classify H).resolve_right fun h => by
    have hs := heven (show swap (0 : Fin 3) 1 ∈ H by rw [h]; trivial)
    rw [Perm.mem_alternatingGroup, Perm.sign_swap (by decide)] at hs
    exact (by decide : (-1 : ℤˣ) ≠ 1) hs

/-- A transitive subgroup containing the swap of the first two letters is the full group. -/
example (H : Subgroup (Perm (Fin 3))) [IsPretransitive H (Fin 3)]
    (h : swap (0 : Fin 3) 1 ∈ H) : H = ⊤ ∧ orbit H (2 : Fin 3) = Set.univ := by
  refine ⟨(ThreeLetters.classify H).resolve_left ?_, orbit_eq_univ _ _⟩
  intro he
  rw [he, Perm.mem_alternatingGroup, Perm.sign_swap (by decide)] at h
  exact (by decide : (-1 : ℤˣ) ≠ 1) h
