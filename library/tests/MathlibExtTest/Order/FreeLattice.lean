/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.FreeLattice

open FreeLattice

private def assignment (b : Bool) : ℕ := if b then 2 else 5

example : lift assignment (of true ⊔ (of false ⊓ of true)) = 2 := by
  simpa only [map_sup, map_inf, lift_of] using
    (show assignment true ⊔ (assignment false ⊓ assignment true) = 2 by decide)

example (g : LatticeHom (FreeLattice Bool) ℕ) (htrue : g (of true) = 2)
    (hfalse : g (of false) = 5) : g = lift assignment := by
  apply hom_ext
  intro b
  cases b
  · exact hfalse
  · exact htrue

example : of true ≠ (of false : FreeLattice Bool) :=
  fun h => Bool.noConfusion (of_injective h)

example : ¬ (of false ≤ (of true : FreeLattice Bool)) := by
  intro h
  have hs : of false ⊔ of true = (of true : FreeLattice Bool) := sup_eq_right.mpr h
  have he := congrArg (lift assignment) hs
  simp only [map_sup, lift_of] at he
  exact (by decide : ¬ (assignment false ⊔ assignment true = assignment true)) he
