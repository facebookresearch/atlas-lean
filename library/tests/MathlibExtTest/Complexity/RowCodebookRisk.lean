/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RowCodebookRisk
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Classical in
example {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (many : 2 < (univ.image f).card) :
    ¬∃ (s : X → Bool) (g : Bool → Y → Bool),
      (∑ x, (univ.filter fun y => f x y ≠ g (s x) y).card) = 0 := by
  intro e; have le := (row_codebook_risk (M := Bool) f).2.2.mp e
  simp only [Fintype.card_bool] at le; omega
