/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.ResidualState

/-! # Support, last-prime intervals and part of the band at 953 -/

namespace MetaMathlibExt.OddPerfectSupport

example : strip 14 385 385 = 55 := by decide
example : supply false [5, 11] = false := by decide
example : supply false [5, 11, 3221] = true := by decide
example : raise false 13 1 = 1 ∧ raise true 13 1 = 4 := by decide
example : pairTest false false [] ⟨1, 2, 1, 2⟩ 7 = false := by decide
example : pairTest true true [5, 7] ⟨1, 2, 6, 7⟩ 11 = true := by decide

-- Fix the exponent of five at two and give the other seven primes lower bounds.
private def wide : Bounds :=
  [(7, 13), (31, 7), (11, 11), (13, 11), (17, 9), (19, 7), (953, 3)].foldl
    (fun w p => w.openAt p.1 (raise false p.1 p.2)) ⟨31, 50, 31, 50⟩

example : wide.start = 1430891 ∧ wide.stop 2 = 2861782 := by decide +kernel
private def retain (q : ℕ) : Bool :=
  Nat.gcd q (Nat.factorial 1740) == 1 &&
    pairTest false false [5, 7, 31, 11, 13, 17, 19, 953] wide q

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
example : (List.range' 2800000 4000).any retain = false := by decide +kernel

end MetaMathlibExt.OddPerfectSupport
