/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SimulateParityByThresholds

open MathlibExt.Complexity.ThresholdCircuits Finset
open scoped BigOperators

open BooleanCube

-- A single parity gate can be replaced by one count threshold at each integer cutoff.
example {n : ℕ} (S : Finset (Fin n)) : ∃ (c : ℝ) (v : Fin 1 × Fin n → ℝ), ∀ x : BoolCube n,
    cubeChi n S x = c + ∑ g : Fin 1 × Fin n, v g *
      (if g.2.val + 1 ≤ (S.filter (fun j => x j = false)).card then 1 else 0) := by
  simpa using threshold_of_parities_simulation (s := 1) (fun _ => S) (fun _ => 1) 0
