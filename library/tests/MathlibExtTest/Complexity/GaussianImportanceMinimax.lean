/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianImportanceMinimax
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (d : ℝ) (pd : 0<d) :
    1≤((1+d)/2)/sqrt d ∧ (1=((1+d)/2)/sqrt d ↔ d=1) := by
  obtain ⟨_,_,all⟩ := gaussian_importance_minimax 0 le_rfl
  obtain ⟨_,_,le,eq⟩ := all 0 d pd
  norm_num at le eq; exact ⟨le,eq⟩
