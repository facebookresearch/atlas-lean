/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OcticGaussPhasesAtSeventeen

import Mathlib

example : ∃ γ : MulChar (ZMod 17) ℂ,
    jacobiSum (γ ^ 2) (γ ^ 2) = -1 + 4 * (ZMod.stdAddChar (1 : ZMod 8)) ^ 2 := by
  obtain ⟨γ, _, _, _, h, _⟩ := MetaMathlibExt.octic_gauss_phases_at_seventeen
  exact ⟨γ, h⟩
