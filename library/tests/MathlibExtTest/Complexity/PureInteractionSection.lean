/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PureInteractionSection
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped NNReal in
example (f : (Fin 3 → Unit) → ℝ) := pure_interaction_section
  (fun (_ : Fin 3) (_ : Unit) => (1 : ℝ≥0)) (by intro; simp)
  univ {0} f (by simpa using dependsOn_univ f) (fun _ => ())
