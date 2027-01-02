/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.IntegerLineCutRatio
import Mathlib.Tactic

/-! # Demand-weighted rounding of line distances

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.3, edge expansion and Theorem 4.14, pp. 88–89; §2.3.4, Definition 2.37, p. 31. Vadhan relates expansion to edge cuts. This finite comparison of two edge tables, including zero-demand thresholds and attainment by cuts, is derived here. -/

open MathlibExt.Combinatorics.IntegerLineCutRatio Finset
namespace IntegerLineCutRatioTest
-- Consecutive edges have capacity 3,1 and demand 0,2. The lower threshold has no demand;
-- the upper threshold has ratio 1/2, strictly better than the full line ratio 4/2.
private def a (e : Bool) : Fin 3 := if e then 1 else 0
private def b (e : Bool) : Fin 3 := if e then 2 else 1
private def c (e : Bool) : ℕ := if e then 1 else 3
private def d (e : Bool) : ℕ := if e then 2 else 0
example : length a b c Fin.val = 4 ∧ length a b d Fin.val = 2 ∧
    cut a b c (fun i ↦ decide (1 < i.val)) = 1 ∧ cut a b d (fun i ↦ decide (1 < i.val)) = 2 := by
  decide +kernel
end IntegerLineCutRatioTest
