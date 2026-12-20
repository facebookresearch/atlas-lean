/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.DecisionTreeSpectralTail
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech.OSSS BooleanCube

-- For a two-leaf tree the degree-above-one bound specializes to one half.
example {n : ℕ} (i : Fin n) :
    (∑ S : Finset (Fin n) with 1 < S.card, boolFourierCoeff n
      (fun x => cubeVal ((DecisionTree.node i (.leaf true) (.leaf false)).eval x)) S ^ 2) ≤ 2 / 4 := by
  convert decision_tree_spectral_tail (DecisionTree.node i (.leaf true) (.leaf false)) 1 using 1; norm_num
