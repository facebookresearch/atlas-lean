/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.FoldedEnergy

open MetaMathlibExt.ZetaTwelfthMoment
open scoped SchwartzMap

example (A : 𝓢(ℝ, ℂ)) (X G t : ℝ) : retained A 0 X G t = 0 := by
  have : modes 0 = ∅ := by ext; simp [mem_modes]
  simp [retained, this]

-- Both signs of a frequency receive the same coefficient; at 2 the divisors cancel.
example : divisorSign (-2) = 0 ∧ divisorSign 2 = 0 := by
  have h : (2 : ℕ).divisors = {1, 2} := by decide
  norm_num [divisorSign, h]
