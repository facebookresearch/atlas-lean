/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.QuartetSignReadsOfRandomParseFrontiers
public meta import CSLibExt.Computability.Languages.QuartetSignReadsOfRandomParseFrontiers

import Mathlib.Tactic
open QuartetFrontiers
open Cslib.Algorithms.Lean.VanEmdeBoasLayout (nodePaths)

example : Panel (BinaryTree.node () (BinaryTree.node () .nil .nil) (BinaryTree.node () .nil .nil)) 4 [[false],[true]] :=
  Panel.join (Panel.join Panel.take Panel.take) (Panel.join Panel.take Panel.take)

example : let t := BinaryTree.node () .nil (BinaryTree.node () .nil (BinaryTree.node () .nil (BinaryTree.node () .nil .nil)))
    ∃ g : List Bool → ℚ, g [] = 3/4 ∧ (∀ i ∈ nodePaths t, 0 < g i ∧ g i < 1) ∧
      ∀ A, Panel t 4 A → (A.map g).prod = (A.map (fun _ => (1/2 : ℚ))).prod :=
  fourAmbiguity (3/4) (by norm_num) (by norm_num)
