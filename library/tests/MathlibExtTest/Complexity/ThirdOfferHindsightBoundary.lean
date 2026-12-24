/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThirdOfferHindsightBoundary
import Mathlib.Tactic

-- Give each grade its actual number of tickets. Evaluate all pairs of integer
-- acceptance thresholds and compare with the better of two joint offers.
private def chips (n : ℕ) := [(0,1),(8,1),(9,n-3),(12,1)]
private def sumPay (n : ℕ) (f : ℕ → ℕ) := ((chips n).map fun (x,w) => w*f x).sum
private def joint (n : ℕ) := n*sumPay n (fun x => sumPay n (max x))
private def online (n : ℕ) :=
  let C := [0,8,9,12,13]
  let m := sumPay n id
  (C.flatMap fun a => C.map fun b => let late := sumPay n (fun y => if b≤y then n*y else m)
    sumPay n (fun x => if a≤x then n*n*x else late)).foldl max 0

example : online 8<joint 8 ∧ online 7=joint 7 ∧ joint 6<online 6 := by decide
