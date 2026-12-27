/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Perm.AdjacentTranspositions

/-!
# Tests for generation of the symmetric group by adjacent transpositions

The two adjacent transpositions of `Fin 3` generate `Equiv.Perm (Fin 3)`, so in particular the
non-adjacent transposition `(0 2)` lies in the subgroup they generate. In degree one the family is
empty and the group is trivial.
-/

public section

open Equiv Equiv.Perm

/-- The adjacent transpositions `(0 1)` and `(1 2)` generate `S₃`. -/
example : Subgroup.closure (Set.range fun i : Fin 2 ↦ swap i.castSucc i.succ) =
    (⊤ : Subgroup (Perm (Fin 3))) :=
  closure_swap_castSucc_succ 2

/-- The non-adjacent transposition `(0 2)` is a product of adjacent ones. -/
example :
    swap (0 : Fin 3) 2 ∈ Subgroup.closure (Set.range fun i : Fin 2 ↦ swap i.castSucc i.succ) := by
  rw [closure_swap_castSucc_succ]
  exact Subgroup.mem_top _

/-- In degree one there are no adjacent transpositions and the closure of the empty family is
already the whole (trivial) group. -/
example : Subgroup.closure (Set.range fun i : Fin 0 ↦ swap i.castSucc i.succ) =
    (⊤ : Subgroup (Perm (Fin 1))) :=
  closure_swap_castSucc_succ 0
