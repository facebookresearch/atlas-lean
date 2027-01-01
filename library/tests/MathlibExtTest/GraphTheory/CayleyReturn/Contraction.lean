/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Contraction
import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.CayleyReturn
open scoped Pointwise

-- A generator error of 1/4 contracts to 1/8 on inputs of amplitude 1 instead of 8.
example {G : Type*} [Group G] [DecidableEq G] (S A : Finset G) (n : ℕ) (hs : Steps S)
    (h : ∀ s ∈ S, Moves A n (S ^ 5) 8 (1 / 4) s) :
    ∀ g ∈ brackets S 1, Moves A n (S ^ 1) 1 (1 / 8) g := by
  have hh := moves_brackets (r := 1) (u := 1) (l := 1) hs hs (by simp) (E := 4)
    (by norm_num) (L := 1) (by norm_num) (by norm_num : (2 : ℝ) * 4 * 1 ≤ 8) (v := 5)
    (by decide) h
  norm_num at hh ⊢
  exact hh
