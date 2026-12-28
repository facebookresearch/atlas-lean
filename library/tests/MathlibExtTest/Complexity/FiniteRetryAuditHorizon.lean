/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteRetryAuditHorizon
import Mathlib.Tactic

-- For each hidden regime count all-miss words using its actual ticket inventory.
-- The mixture picks one of two regimes once, rather than resampling between attempts.
private def misses (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => ((List.range n).map fun _ => misses n k).sum
private def fitsAt (k : ℕ) :=
  let mix := misses 8 k+misses 24 k
  let fixed := 2*misses 17 k
  32*((mix-fixed)+(fixed-mix))≤2*32^k

private instance fitsAtDecidable (k : ℕ) : Decidable (fitsAt k) := by unfold fitsAt; infer_instance

example : fitsAt 1 ∧ fitsAt 2 ∧ ¬fitsAt 3 := by decide
