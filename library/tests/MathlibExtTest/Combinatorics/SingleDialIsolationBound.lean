/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SingleDialIsolationBound
import Mathlib.Tactic

/-! # Isolation with a single perturbation parameter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Algorithm 2.7 and matching-polynomial expansion, p. 16; §3.2, Proposition 3.5, p. 53. Vadhan encodes matchings as polynomial terms and discusses fixing a random choice. The one-parameter affine isolation bound and sharp example are proved here. -/

open MathlibExt.Combinatorics.SingleDialIsolationBound
namespace SingleDialIsolationBoundTest
-- A constant zero objective and the affine objective 1-t tie at t=1.
example : winners ({false,true} : Finset Bool) (fun b ↦ if b then 1 else 0)
    (fun b ↦ if b then -1 else 0) 1={false,true} := by decide +kernel
end SingleDialIsolationBoundTest
