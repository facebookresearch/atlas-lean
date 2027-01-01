/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.GroupAction.NormalizerFixedTuples

/-!
# Tests for normalizers on fixed tuples
-/

open MulAction ConjAct
open scoped Pointwise

-- At full length the trivial subgroup permits every reordering of the tuple.
example (x y : Fin 3 ↪ Fin 3) :
    ∃ n ∈ Subgroup.normalizer ((⊥ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))),
      n • x = y := by
  let := Equiv.Perm.isMultiplyPretransitive (Fin 3) 3
  have fixed (z : Fin 3 ↪ Fin 3) (i : Fin 3) :
      z i ∈ fixedPoints (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) := by
    rw [mem_fixedPoints]
    intro h
    rw [Subgroup.smul_def, Subgroup.mem_bot.mp h.property, one_smul]
  apply (normalizer_transitive_on_fixed_tuples_iff x bot_le).mpr _ x y (fixed x) (fixed y)
  intro g _
  exact ⟨1, Subgroup.one_mem _, by rw [Subgroup.smul_bot, Subgroup.smul_bot]⟩

-- The empty tuple is fixed by the whole group, even for a nonnormal subgroup.
example (a : Fin 0 ↪ Fin 3) (g : Equiv.Perm (Fin 3)) :
    let H := stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)
    ∃ u ∈ stabilizer (Equiv.Perm (Fin 3)) a, toConjAct u • H = toConjAct g • H := by
  intro H
  let := Equiv.Perm.isMultiplyPretransitive (Fin 3) 0
  have all_le (K : Subgroup (Equiv.Perm (Fin 3))) : K ≤ stabilizer (Equiv.Perm (Fin 3)) a := by
    intro u _
    exact mem_stabilizer_iff.mpr (Subsingleton.elim _ _)
  apply (normalizer_transitive_on_fixed_tuples_iff a (all_le H)).mp _ g (all_le _)
  exact fun _ _ _ _ ↦ ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩
