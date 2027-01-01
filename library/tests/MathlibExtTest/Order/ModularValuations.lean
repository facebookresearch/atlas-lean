/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.ForbiddenSublattices
import MathlibExt.Order.ModularValuations

/-!
# Tests for modular valuations

Height works even at length zero. The pentagon rules out strictly monotone modular valuations.
-/

open JaccardLattice MathlibExt.Order.ForbiddenSublattices

example : IsModularValuation (fun x : PUnit ↦ ((Order.height x).toNat : ℝ)) :=
  isModularValuation_height PUnit

example {v : N₅ → ℝ} (hv : IsModularValuation v) : ¬ StrictMono v := by
  intro h
  have hN := (not_distrib_not_modular_iff_embeds N₅).2.2.2 ⟨LatticeHom.id N₅, fun _ _ e ↦ e⟩
  exact hN (hv.isModularLattice_of_strictMono h)
