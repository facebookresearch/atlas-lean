/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HermiteDiagonalGeneratorDomain
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (a : ℕ → ℝ) (h : Summable (fun i => (a i)^2)) :=
  (hermite_diagonal_generator_domain id a h).2 1 (by norm_num)
