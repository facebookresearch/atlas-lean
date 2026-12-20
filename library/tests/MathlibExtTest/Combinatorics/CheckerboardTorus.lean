/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CheckerboardTorus

/-! # Boundary cases for the checkerboard torus -/

open CheckerboardTorus

-- On the smallest allowed torus the second coordinate wraps from 3 to 0.
example : diagonal ((0 : ZMod 4), 0) ∩ diagonal (0, 1) = {(1, 0)} := by
  apply Set.ext
  simp only [diagonal, face, Set.mem_inter_iff, Set.mem_prod, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  decide

-- Modulo two, two different axial neighbors already have the same image.
example : ¬ Set.InjOn diagonal {((1 : ZMod 2), 0), (0, 1)} := by
  intro h
  have he : diagonal ((1 : ZMod 2), 0) = diagonal (0, 1) := by rfl
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.fst (h (by simp) (by simp) he))

#print axioms CheckerboardTorus.even_add_intCast_iff
#print axioms CheckerboardTorus.diagonal_even
#print axioms CheckerboardTorus.diagonal_bijOn_neighbors
