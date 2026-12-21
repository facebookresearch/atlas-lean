/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Cardinal.Free
import MathlibExt.GroupTheory.CountableFolnerCriterion

/-!
# Tests for the countable Følner criterion

These examples apply
`MathlibExt.GroupTheory.CountableFolnerCriterionWanted.countable_folner_criterion`
in both directions to the noncommutative group of permutations of three elements,
and exclude right Følner sequences for the free group on two generators.

## References

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and
new*, arXiv:1707.08898v2, §5.1, Definition 5.1 and (5.1)–(5.3) (right translates).
-/

namespace MathlibExtTest.GroupTheory.CountableFolnerCriterion

open MathlibExt.GroupTheory.CountableFolnerCriterionWanted

example : ∃ F : ℕ → Finset (Equiv.Perm (Fin 3)), RightFolner.IsRightFolnerSequence F :=
  (countable_folner_criterion (Equiv.Perm (Fin 3))).mp (isAmenable_of_finite _)

example : IsAmenable (Equiv.Perm (Fin 3)) :=
  (countable_folner_criterion (Equiv.Perm (Fin 3))).mpr
    ⟨fun _ ↦ Finset.univ, RightFolner.isRightFolnerSequence_univ⟩

open scoped Classical in
example : ¬ ∃ F : ℕ → Finset (FreeGroup (Fin 2)), RightFolner.IsRightFolnerSequence F := by
  classical
  intro h
  exact not_isAmenable_of_freeGroupRankTwo_embedding (MonoidHom.id _) Function.injective_id
    ((countable_folner_criterion (FreeGroup (Fin 2))).mpr h)

end MathlibExtTest.GroupTheory.CountableFolnerCriterion
