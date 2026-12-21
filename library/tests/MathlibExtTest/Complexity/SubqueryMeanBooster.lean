/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SubqueryMeanBooster
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : (Fin n → Bool) → Finset (Fin n))
    (non : ∀ x, (S x).Nonempty) (two : ∀ x, (S x).card ≤ 2) :=
  (subquery_mean_booster (fun _ (b : Bool) => b) f S non two (1/8) (by norm_num)).2
