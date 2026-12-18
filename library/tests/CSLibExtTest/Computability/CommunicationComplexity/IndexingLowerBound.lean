/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.CommunicationComplexity.IndexingLowerBound

open Cslib.OneWayCommunicationComplexityWanted Cslib.IndexingRandomizedLowerBoundWanted
open MathlibExt.Computability.CommunicationComplexity

-- A Bob node above an Alice node is not one-way.
example : ¬IsOneWay (Protocol.bob (fun _ => true)
    (Protocol.alice (fun _ => true) (.output false) (.output true)) (.output false) :
      Protocol Bool Bool) := by
  simp [IsOneWay, IsBobOnly]

-- Alice speaks first, then Bob: one-way, and only Alice's node is counted.
example : IsOneWay (Protocol.alice (fun x : Bool => x)
    (Protocol.bob (fun y : Bool => y) (.output false) (.output true)) (.output true)) := by
  simp [IsOneWay, IsBobOnly]

example : oneWayDepth (Protocol.alice (fun x : Bool => x)
    (Protocol.bob (fun y : Bool => y) (.output false) (.output true)) (.output true)) = 1 := by
  simp [oneWayDepth]

-- The distributional bound holds for `n = 0`, which the randomized statement excludes.
example (p : Protocol (Fin 0 → Bool) (Fin 0)) (hp : IsOneWay p) :
    (1 - Real.binEntropy 0 / Real.log 2) * ((0 : ℕ) : ℝ) ≤ oneWayDepth p :=
  oneWayDepth_indexing_lower_bound 0 le_rfl (by norm_num) hp (by simp)

-- At `ε = 1/2` the bound is attained: answering `false` without any message errs on one of the
-- two input pairs of `n = 1`, and the bound is `0`.
example : (1 - Real.binEntropy (1 / 2) / Real.log 2) * ((1 : ℕ) : ℝ) ≤
    oneWayDepth (Protocol.output false : Protocol (Fin 1 → Bool) (Fin 1)) := by
  refine oneWayDepth_indexing_lower_bound 1 (by norm_num) le_rfl trivial ?_
  have h : (Finset.univ.filter fun xi : (Fin 1 → Bool) × Fin 1 =>
      (Protocol.output false : Protocol (Fin 1 → Bool) (Fin 1)).eval xi.1 xi.2 ≠ xi.1 xi.2).card =
        1 := by
    decide
  rw [h]
  norm_num

example : (1 - Real.binEntropy (1 / 2) / Real.log 2) * ((1 : ℕ) : ℝ) = 0 := by
  rw [one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']
  simp

-- Without errors, Alice sends at least `n` bits.
example : (2 : ℝ) ≤
    oneWayRandComplexity (fun (x : Fin 2 → Bool) (i : Fin 2) => x i) Set.univ 0 := by
  simpa using oneWayRandComplexity_indexing_lower_bound 2 (by norm_num) 0 le_rfl (by norm_num)

-- The randomized bound at `n = 0`, which the statement for `n ≥ 1` excludes.
example : (1 - Real.binEntropy (1 / 4) / Real.log 2) * ((0 : ℕ) : ℝ) ≤
    oneWayRandComplexity (fun (x : Fin 0 → Bool) (i : Fin 0) => x i) Set.univ (1 / 4) :=
  le_oneWayRandComplexity_indexing 0 (by norm_num) (by norm_num)

-- The randomized bound at `ε = 1/2`, which the statement for `ε < 1/2` excludes.
example : (1 - Real.binEntropy (1 / 2) / Real.log 2) * ((3 : ℕ) : ℝ) ≤
    oneWayRandComplexity (fun (x : Fin 3 → Bool) (i : Fin 3) => x i) Set.univ (1 / 2) :=
  le_oneWayRandComplexity_indexing 3 (by norm_num) le_rfl
