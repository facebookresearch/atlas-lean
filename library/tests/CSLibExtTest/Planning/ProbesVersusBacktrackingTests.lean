/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.ProbesVersusBacktracking
import Mathlib.Tactic.NormNum

/-!
# Tests for random probes versus randomized depth-first search

* In the tree of depth $3$, two sibling leaves as solutions cost $4$ leaves on average, and two
  solutions in different halves cost $5/2$; both lie within the bounds $5/2$ and $4$.
* For $N = 1024$ leaves and $G = 32$ solutions, randomized depth-first search visits $497$ leaves on
  average when the solutions fill one subtree and $33/2$ when they are spread out, against $32$
  random probes.

The examples have no hypothesis.
-/

namespace CSLibExtTest.Planning.ProbesVersusBacktracking

open Cslib.Planning.ProbesVersusBacktracking

/-- In the tree of depth $3$, two sibling leaves as solutions cost $4$ leaves on average. -/
example : (clustered 3 1).card = 2 ∧ dfsMean 3 (clustered 3 1) = 4 := by
  obtain ⟨h1, h2⟩ := dfsMean_clustered (d := 3) (k := 1) (by norm_num)
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- In the tree of depth $3$, two solutions in different halves cost $5/2$ leaves on average. -/
example : (spread 3 1).card = 2 ∧ dfsMean 3 (spread 3 1) = 5 / 2 := by
  obtain ⟨h1, h2⟩ := dfsMean_spread (d := 3) (k := 1) (by norm_num)
  exact ⟨h1, by rw [h2]; norm_num⟩

/-- In the tree of depth $3$ with two solutions, the bounds are $5/2$ and $4$. -/
example : (5 / 2 : ℝ) ≤ dfsMean 3 (clustered 3 1) ∧ dfsMean 3 (clustered 3 1) ≤ 4 := by
  have hG := (dfsMean_clustered (d := 3) (k := 1) (by norm_num)).1
  obtain ⟨h1, h2⟩ := dfsMean_bounds (clustered 3 1) (by rw [hG]; norm_num)
  rw [hG] at h1 h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- For $N = 1024$ and $G = 32$, clustered solutions cost $497$ leaves on average. -/
example : dfsMean 10 (clustered 10 5) = 497 := by
  rw [(dfsMean_clustered (d := 10) (k := 5) (by norm_num)).2]
  norm_num

/-- For $N = 1024$ and $G = 32$, spread solutions cost $33/2$ leaves on average. -/
example : dfsMean 10 (spread 10 5) = 33 / 2 := by
  rw [(dfsMean_spread (d := 10) (k := 5) (by norm_num)).2]
  norm_num

/-- For $N = 1024$ and $G = 32$, random probing needs $32$ probes on average. -/
example : HasSum (fun k : ℕ => (k + 1) * (1 - 32 / 2 ^ 10 : ℝ) ^ k * (32 / 2 ^ 10)) 32 := by
  have hG := (dfsMean_clustered (d := 10) (k := 5) (by norm_num)).1
  have h := hasSum_probes (clustered 10 5) (by rw [hG]; norm_num)
  rw [hG] at h
  norm_num at h ⊢
  exact h

end CSLibExtTest.Planning.ProbesVersusBacktracking
