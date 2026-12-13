/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PositivePoissonTieShape
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The diagonal mass, up to its common normalizing factor, sums over the
-- possible shared counts. For the same independent model, only ratios or
-- conditional bin probabilities lose the separate private rates: they depend on
-- the product of the two, not on their sum. T omits the factor exp(−a−b−c), so the
-- raw masses for the private rates (1,6) and (2,3) differ.
example (a b c : ℝ) :
    let T := fun (x y : ℝ) n => ∑ k∈range (n+1),c^k/k.factorial*
      (x^(n-k)/(n-k).factorial)*(y^(n-k)/(n-k).factorial)
    T a b 1=c+a*b ∧ T a b 2=c^2/2+c*(a*b)+(a*b)^2/4 ∧
      T a b 3=c^3/6+c^2*(a*b)/2+c*(a*b)^2/4+(a*b)^3/36 ∧
      ∀ n,T 1 6 n=T 2 3 n := by
  intro T; refine ⟨?_,?_,?_,?_⟩
  · norm_num [T,sum_range_succ,Nat.factorial]; ring
  · norm_num [T,sum_range_succ,Nat.factorial]; ring
  · norm_num [T,sum_range_succ,Nat.factorial]; ring
  · intro n; apply sum_congr rfl; intro k _
    have h := mul_pow (2:ℝ) 3 (n-k); norm_num at h; rw [h]; simp; ring
