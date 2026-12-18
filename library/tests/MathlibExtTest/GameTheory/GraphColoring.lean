/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.GraphColoring
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.GraphColoring

-- The same all-one-color assignment gives payoff 2 without edges, and 0 on the two-vertex clique.
example : (game (⊥ : SimpleGraph (Fin 2))).payoff 0 (fun _ => 0) = 2 := by
  norm_num [game]

example : (game (⊤ : SimpleGraph (Fin 2))).payoff 0 (fun _ => 0) = 0 := by
  simp [game]
