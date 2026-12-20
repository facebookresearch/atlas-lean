/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NestedModelAIC
import Mathlib.Tactic.NormNum

open NestedModel

-- A larger model can have a negative cutoff: subtraction must not truncate in ℕ.
example : cutoff (fun _ : Finset Bool => 0) ∅ 2 = -4 := by norm_num [cutoff]

-- At the same size, a tied removal bound is already essential, but an empty removal is not.
example : Essential (fun _ : Finset Bool => 5) {false, true} {true} {false} {true} ∧
    ¬ Essential (fun _ : Finset Bool => 5) {false, true} {true} {false} ∅ := by
  simp [Essential, cutoff]

-- With disjoint two-element sets the exchange can remove every initial element.
example : ∃ T ⊆ ({0, 1} : Finset ℕ), ∃ R ⊆ ({0, 1, 2, 3} : Finset ℕ) \ {0, 1},
    R.card = T.card ∧ R ∪ ({0, 1} \ T) = {2, 3} :=
  exists_exchange (by decide) (by decide)
