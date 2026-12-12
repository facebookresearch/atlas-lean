/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MaxCutThresholdPadding
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.MaxCut Finset
open scoped BigOperators

example {V : Type} (E : List (V × V)) (ok : ∀ e ∈ E, e.1 ≠ e.2) (k : ℕ) (hk : k ≤ E.length) :=
  max_cut_threshold_padding 2 3 (by decide) (by decide) E ok k hk
