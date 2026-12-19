/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NearestReversibleFlows
import Mathlib.Tactic

/-! # Reversible approximation of stationary traffic

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, discussion of directed and undirected walk matrices, pp. 35–36; Definition 2.50, p. 37. Vadhan relates graph edges to one-step walk probabilities and considers regular graphs. The two metric minimizations over reversible traffic with prescribed stationary weights are derived here. -/

open MathlibExt.Probability.NearestReversibleFlows Finset
namespace NearestReversibleFlowsTest
-- A three-cycle with one unit on each forward edge: averaging puts 1/2 on both directions.
-- Keeping only diagonal traffic is feasible but costs strictly more in absolute correction.
private def F (i j : Fin 3) : ℝ := if i+1=j then 1 else 0
example : (∑ i, ∑ j, |F i j-(F i j + F j i)/2|) = 3 ∧
    (∑ i, ∑ j, |F i j-(if i=j then 1 else 0)|) = 6 := by
  norm_num [F,Fin.sum_univ_succ]
end NearestReversibleFlowsTest
