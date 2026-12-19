/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeEnumeration

open Filter Asymptotics Real

example : (fun n : ℕ => (Nat.nth Squarefree (n - 1) : ℝ) - π ^ 2 / 6 * n) =O[atTop]
    (fun n : ℕ => √(n : ℝ)) := Nat.nth_squarefree_error_isBigO

#print axioms Nat.nth_squarefree_error_isBigO
