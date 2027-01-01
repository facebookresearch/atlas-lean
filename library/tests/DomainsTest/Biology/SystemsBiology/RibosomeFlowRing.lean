/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RibosomeFlowRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open Biology.RibosomeFlowRing

-- With only the last site occupied, the first site receives the entire outgoing flux.
example (a b c : ℝ) : vectorField ![a, b, c] ![0, 0, 1] 0 = c := by
  change c * 1 * (1 - 0) - a * 0 * (1 - 0) = c
  simp

-- In a two-site ring the same neighbour supplies the incoming and outgoing edges.
example (a b u v : ℝ) : vectorField ![a, b] ![u, v] 1 = a * u * (1 - v) - b * v * (1 - u) := by
  rfl

example (rates : Fin 2 → ℝ) : vectorField rates 0 = 0 ∧ vectorField rates 1 = 0 := by
  constructor <;> ext i <;> simp [vectorField, flux]

-- Conservation includes time zero and does not depend on equal rates.
example {x : ℝ → Fin 2 → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => vectorField ![1, 3]) (Set.Ici 0))
    (t : ℝ) (ht : 0 ≤ t) : x t 0 + x t 1 = x 0 0 + x 0 1 := by
  simpa only [Fin.sum_univ_two] using sum_eq_initial hx ht

example : (1 : ℝ) ^ 2 = (∏ _i : Fin 2, (4 : ℝ)) * (∏ _i : Fin 2, (1 / 2 : ℝ)) ^ 2 := by
  apply pow_eq_of_balance (rates := fun _ => 4) (x := fun _ => 1 / 2)
  · intro i
    norm_num [flux]
  · norm_num
