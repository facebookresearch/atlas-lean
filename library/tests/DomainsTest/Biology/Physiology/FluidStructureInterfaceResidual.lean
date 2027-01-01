/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.FluidStructureInterfaceResidual
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the fluid–structure interface residual
-/

namespace DomainsTest.Biology.Physiology.FluidStructureInterfaceResidual

open Domains.Biology.Physiology.FluidStructureInteraction

-- The residual vanishes exactly at the solutions of the implicit interface equation.
example {D L : Type*} [AddCommGroup D] (F : D → L) (S : L → D) (x : D) :
    interfaceResidual F S x = 0 ↔ SolvesInterfaceEquation F S x := by
  simp [interfaceResidual, SolvesInterfaceEquation, sub_eq_zero]

-- A scalar example: the load is twice the displacement and the structure returns a quarter of
-- the load, so the residual at `6` is `6 - 3 = 3`.
example : interfaceResidual (fun x : ℝ => 2 * x) (fun y => y / 4) 6 = 3 := by
  norm_num [interfaceResidual]

-- In that example the only solution of the interface equation is `0`.
example (x : ℝ) : SolvesInterfaceEquation (fun x : ℝ => 2 * x) (fun y => y / 4) x ↔ x = 0 := by
  simp only [SolvesInterfaceEquation]
  constructor <;> intro h <;> linarith

-- An interface equation without any structure on the displacements: a point is a solution
-- exactly when the round trip through the two operators returns it.
example : SolvesInterfaceEquation (fun b : Bool => !b) (fun b => !b) true := rfl

end DomainsTest.Biology.Physiology.FluidStructureInterfaceResidual
