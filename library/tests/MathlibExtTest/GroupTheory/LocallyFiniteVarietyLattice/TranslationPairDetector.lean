/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.TranslationPairDetector

/-! Changing the kernel part of the conjugator leaves the bracket unchanged. -/

open MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
open SemidirectProduct
open scoped commutatorElement

example {H : Type} [Group H] (x y : Layer H) (g : Extension H) :
    ⁅(inl x : Extension H), (inl y * g) * inl x * (inl y * g)⁻¹⁆ =
      ⁅(inl x : Extension H), g * inl x * g⁻¹⁆ := by
  rw [Extension.conjugate, Extension.conjugate]
  simp

example {H : Type} [Group H] (t : Array₂ H) :
    Extension.embed t * Extension.embed t = 1 := by
  rw [← Extension.embed_add, ZModModule.add_self, Extension.embed_zero]
