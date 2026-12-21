/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CountShortProtocols
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Classical in
example (X Y : Type*) [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 8) (hY : Fintype.card Y = 8) :
    ∃ f : X → Y → Bool, ¬∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ 1 := by
  classical
  by_contra! allEasy
  have bound := short_protocol_count X Y 1
  dsimp only at bound
  have every : (univ.filter fun f : X → Y → Bool =>
      ∃ P : Protocol X Y, P.Computes f ∧ P.depth ≤ 1) = univ :=
    filter_eq_self.mpr fun f _ => allEasy f
  rw [every,card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,hX,hY] at bound
  norm_num at bound
