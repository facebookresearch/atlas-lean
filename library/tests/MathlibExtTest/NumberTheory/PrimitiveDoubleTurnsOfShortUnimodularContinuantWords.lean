/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitiveDoubleTurnsOfShortUnimodularContinuantWords

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (List ℤ), s.card = 176 := by
  obtain ⟨classes, _, sizes, _⟩ := primitive_double_turns_of_short_unimodular_continuant_words
  exact ⟨classes 6 24, (sizes 6).2⟩
