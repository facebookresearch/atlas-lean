/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AsymmetricMinimaxDecoder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory

-- In the book’s example, announce the first message with probability 1/7
-- after output zero and certainly after one. Equality allows no other pair.
example : let R := fun u v : ℝ => max ((1/2)*(1-u) + (1/2)*(1-v)) ((2/3)*u+(1/3)*v)
    ∀ u v : ℝ, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
      3/7 ≤ R u v ∧ (R u v = 3/7 ↔ u = 1/7 ∧ v = 1) := by
  intro R u v hu hv
  have h := (asymmetric_minimax_decoder (1/2) (1/3)
    (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 u v hu hv
  dsimp only [R]
  norm_num at h ⊢
  exact h
