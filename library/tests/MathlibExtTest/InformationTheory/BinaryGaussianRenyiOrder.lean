/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryGaussianRenyiOrder
import Mathlib.Tactic.Linarith

open Real
open MathlibExt.InformationTheory (bernoulliMass bernoulliKL chernoffCoeff)

example {ε : ℝ} (hε : 0 < ε) :
    let p := exp ε / (1+exp ε)
    (-2) * log (chernoffCoeff (bernoulliMass p) (bernoulliMass (1-p)) (1/2)) <
      ε^2/4 := by
  obtain ⟨hlt, heq⟩ := InformationTheory.binary_gaussian_renyi_order
    (α := (1/2:ℝ)) hε (by norm_num)
  rw [heq] at hlt
  norm_num at hlt ⊢
  linarith only [hlt]

example {ε : ℝ} (hε : 0 < ε) :
    let p := exp ε / (1+exp ε)
    bernoulliKL p (1-p) < ε^2/2 := by
  obtain ⟨hlt, heq⟩ := InformationTheory.binary_gaussian_renyi_order
    (α := 1) hε zero_lt_one
  rw [heq] at hlt
  simpa using hlt
