/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Perm.AlternatingNormalThreeCycle

/-!
# Tests for normal subgroups of an alternating group that contain a 3-cycle

In the alternating group of `Fin 5`, the normal closure of the 3-cycle `(0 1 2)` contains every
3-cycle and is the whole group.
-/

namespace MathlibExtTest.GroupTheory.Perm.AlternatingNormalThreeCycle

open Equiv Equiv.Perm MetaMathlibExt

-- The 3-cycle `(0 1 2)` of `Fin 5`, written as a product of two swaps.
theorem isThreeCycle_swap_swap : IsThreeCycle (swap (0 : Fin 5) 1 * swap 0 2) :=
  isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

-- The normal closure of `(0 1 2)` in `A_5` is the whole group.
example : Subgroup.normalClosure
    {(⟨swap 0 1 * swap 0 2, isThreeCycle_swap_swap.mem_alternatingGroup⟩ :
      alternatingGroup (Fin 5))} = ⊤ :=
  (alternatingGroup_normal_eq_top_of_isThreeCycle_mem 5 le_rfl _ (Subgroup.normalClosure_normal)
    ⟨_, Subgroup.subset_normalClosure rfl, isThreeCycle_swap_swap⟩).2

-- That normal closure contains the 3-cycle `(2 3 4)`.
example : (⟨swap 2 3 * swap 2 4,
      (isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).mem_alternatingGroup⟩ :
      alternatingGroup (Fin 5)) ∈ Subgroup.normalClosure
    {(⟨swap 0 1 * swap 0 2, isThreeCycle_swap_swap.mem_alternatingGroup⟩ :
      alternatingGroup (Fin 5))} :=
  (alternatingGroup_normal_eq_top_of_isThreeCycle_mem 5 le_rfl _ (Subgroup.normalClosure_normal)
    ⟨_, Subgroup.subset_normalClosure rfl, isThreeCycle_swap_swap⟩).1 _
    (isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide))

end MathlibExtTest.GroupTheory.Perm.AlternatingNormalThreeCycle
