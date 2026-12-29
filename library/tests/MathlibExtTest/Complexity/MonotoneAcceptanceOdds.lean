/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonotoneAcceptanceOdds
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {n : ℕ} (f : (Fin n → Bool) → Bool) (h : Monotone f) :=
  (monotone_acceptance_odds f h).2 (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
