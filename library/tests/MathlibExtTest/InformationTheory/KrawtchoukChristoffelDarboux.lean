/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KrawtchoukChristoffelDarboux
import Mathlib.Tactic.NormNum

open MathlibExt.InformationTheory Polynomial Finset

-- At length two the kernel through degree one is negative at the opposite weights.
example : let K := fun k : ℕ => (binaryKrawtchouk 2 k).map (algebraMap ℚ ℝ)
    (∑ k ∈ range 2, (K k).eval 0 * (K k).eval 2 / (2 : ℕ).choose k) = -1 := by
  apply (binaryKrawtchouk_christoffelDarboux (t := 1) (by decide : 1 < 2)
    (by norm_num : (0 : ℝ) ≠ 2)).trans
  norm_num [binaryKrawtchouk, sum_range_succ, descPochhammer_succ_right, Nat.factorial_succ,
    Polynomial.map_comp, Polynomial.eval_comp]
