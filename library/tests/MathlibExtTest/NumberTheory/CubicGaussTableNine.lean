/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CubicGaussTableNine

open MetaMathlibExt

example : ∃ χ : DirichletCharacter ℂ 9, χ.IsPrimitive := by
  obtain ⟨χ,h,_⟩ := cubic_character_conductor_nine_gauss_table
  exact ⟨χ,h⟩
