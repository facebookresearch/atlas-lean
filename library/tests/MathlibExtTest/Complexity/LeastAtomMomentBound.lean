/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LeastAtomMomentBound
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (S : Finset ℝ) (hs : S.Nonempty)
    (law : {p : ℝ → ℝ // (∀ x ∈ S, 0 < p x) ∧ (∑ x ∈ S, p x) = 1}) :=
  least_atom_moment_bound S hs law 4 (by norm_num)
