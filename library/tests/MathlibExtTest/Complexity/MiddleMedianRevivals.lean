/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MiddleMedianRevivals
import Mathlib.Tactic

-- Count complete panel ticket words by how many fall on one side of the median.
-- Equal regime weights, common 300-ticket alphabet; normalize only by panel size.
private def maj (p n : ℕ) := ((List.range (n+1)).map fun i => let k := n+1+i
  let N := 2*n+1
  (N.factorial/(k.factorial*(N-k).factorial))*p^k*(300-p)^(N-k)).sum
private def mid (n : ℕ) := 2*300^(2*n+1)-maj 200 n-maj 50 n-maj 153 n-maj 144 n
private def rises (n : ℕ) := decide (300^2*mid n<mid (n+1))

example : rises 0=true ∧ rises 2=false ∧ rises 25=true := by decide
