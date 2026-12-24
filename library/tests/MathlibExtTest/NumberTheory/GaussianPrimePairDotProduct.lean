/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianPrimePairDotProduct
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Two dot-product checks: for $(1+2i,3+2i)$, $(7/5)=(7/13)=-1$; for $(1+4i,5+2i)$,
-- $(13/17)=(13/29)=1$.
example :
    jacobiSym (1 * 3 + 2 * 2) 5 = -1 ∧ jacobiSym (1 * 3 + 2 * 2) 13 = -1 ∧
    jacobiSym (1 * 5 + 4 * 2) 17 = 1 ∧ jacobiSym (1 * 5 + 4 * 2) 29 = 1 := by norm_num

#print axioms MetaMathlibExt.gaussian_prime_pair_dot_product
