/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.SingleBankOptimalProjectionOntoParseFrontiers
public meta import CSLibExt.Computability.Languages.SingleBankOptimalProjectionOntoParseFrontiers

import Mathlib.Tactic
open FrontierTransport Finset
open SimpleGraph.HasCliqueWidthAtMost (Shape Leaves)

example : ShuffleSign.crossings [true,false,false] = 2 ∧
    ShuffleSign.crossings ([true,false,false].map Bool.not) = 0 := by decide

private abbrev Sample := Fin 2 × Fin 3 × Fin 4
private def ticketProjection (x : Sample) : Bool × Bool × Bool :=
  (decide (x.1.val = 1),decide (x.2.1.val = 2 ∨ (x.2.1.val = 1 ∧ x.2.2.val % 2 = 1)),
    decide (2 ≤ x.2.2.val))
example : (∀ b, (univ.filter (fun x => ticketProjection x = b)).card = 3) ∧
    (∀ x : Sample, x.2.1.val = 0 → (ticketProjection x).2.1 = false) ∧
    (∀ x : Sample, x.2.1.val = 2 → (ticketProjection x).2.1 = true) := by decide +kernel

private def comb := Shape.fork (.fork (.fork .tip .tip) .tip) .tip
private noncomputable def marks4 : Ticket comb :=
  ([false,true,false,false],([false,true,false],([true,false],(),()),()),())
example : ∃! w : List (Leaves comb), w.Perm (names comb) ∧ extract comb w = marks4 :=
  physical comb marks4 (by unfold comb marks4; dsimp [fits,names]; decide)
