/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.GreedyConnection
import Mathlib.Tactic.NormNum

/-!
# Tests for joining each new point to its nearest earlier point

* With no point, or with a single point, nothing is paid.
* The dyadic order of $1$ is $0$, $1$, $1/2$.
* The dyadic order of $3$ ($9$ points) has greedy cost $5/2$, and the bound against tours gives
  $5/2 \le (H_9 - 1) \cdot 2$.
* For two distinct points $x, y$ and a path from $x$ to $y$ as the spanning tree, the bound
  against spanning trees gives greedy cost at most $d(x, y)$.

The last example assumes distances that satisfy `IsMetricCost` and two distinct points; every
other hypothesis is proved.
-/

open Cslib.Algorithms.Lean.MetricTSP Cslib.Algorithms.Lean.Online.GreedyConnection

namespace CSLibExtTest.Algorithms.Lean.Online.GreedyConnection

-- With no point, nothing is paid.
example {α : Type*} (d : α → α → ℝ) : greedyCost d [] = 0 := by
  simp [greedyCost]

-- A single point pays nothing.
example {α : Type*} (d : α → α → ℝ) (x : α) : greedyCost d [x] = 0 := by
  simp [greedyCost]

-- The dyadic order of `1`.
example : dyadicOrder 1 = [0, 1, 1 / 2] := by
  simp [dyadicOrder]

-- Nine dyadic points: greedy cost `5/2`, within `H_9 - 1` times the tour of cost `2`.
example : greedyCost (fun x y : ℝ => |x - y|) (dyadicOrder 3) = 5 / 2 ∧
    greedyCost (fun x y : ℝ => |x - y|) (dyadicOrder 3) ≤
      ((harmonic (dyadicOrder 3).length : ℝ) - 1) * 2 := by
  obtain ⟨h1, h2, h3⟩ := greedyCost_dyadicOrder 3
  have hd : IsMetricCost (fun x y : ℝ => |x - y|) :=
    ⟨fun x y => abs_sub_comm x y, fun x => by simp, fun x y => abs_nonneg _,
      fun x y z => abs_sub_le x y z⟩
  have h := greedyCost_le_harmonic_mul_tourCost hd h2
  rw [h3] at h
  refine ⟨by rw [h1]; norm_num, h⟩

-- Two points and a path between them: the greedy cost is at most their distance.
example {α : Type*} {d : α → α → ℝ} (hd : IsMetricCost d) {x y : α} (hxy : x ≠ y) :
    greedyCost d [x, y] ≤ d x y := by
  have hT : IsSpanning [x, y] x (Forest.chain [y]) := ⟨by simp [hxy], by simp⟩
  have h := greedyCost_le_two_harmonic_mul_weight hd hT
  have hw : (Forest.chain [y]).weight d x = d x y := by simp [pathFrom]
  have hH : (harmonic ([x, y] : List α).length : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  rw [hw, hH] at h
  linarith

end CSLibExtTest.Algorithms.Lean.Online.GreedyConnection
