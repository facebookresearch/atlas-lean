/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.DepthFirstBranchAndBound
import Mathlib.Tactic.NormNum

/-!
# Tests for depth-first branch and bound and the order of the children

* The costs $2, 1, 0$ and the depth $3$: $16$ visited nodes, which is $(d + 1)(Cd + 2)/2$ for
  $C = 2$.
* The costs $0, 2, 1$ and the depth $4$: $5$ visited nodes.
* The costs $3, 1, 0$ and the depth $3$: $19$ visited nodes, within the bounds $4$ and $22$, and
  the search ends with the incumbent $0$.
* The costs $1, 2$, which contain no $0$, and the depth $5$: $13$ visited nodes; the costs $0, 1$
  and the depth $5$: $6$ visited nodes.
* The depth $0$: one visited node, for every list of costs.
* The single cost $0$: $d + 1$ visited nodes for every depth $d$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Planning.DepthFirstBranchAndBound

open Cslib.Planning.DepthFirstBranchAndBound

/-- With the costs $2, 1, 0$ in this order and the depth $3$, the search visits $16$ nodes, which
is $(d + 1)(Cd + 2)/2$ for $C = 2$ and $d = 3$. -/
example : (branchAndBound [2, 1, 0] 3 0 ⊤).1 = 16 := by
  have h := branchAndBound_range_reverse 2 3
  have e : (List.range (2 + 1)).reverse = [2, 1, 0] := by decide
  rw [e] at h
  omega

/-- With the costs $0, 2, 1$ in this order and the depth $4$, the search visits $5$ nodes. -/
example : (branchAndBound [0, 2, 1] 4 0 ⊤).1 = 5 :=
  branchAndBound_zero_cons [2, 1] 4

/-- With the costs $3, 1, 0$ in this order and the depth $3$, the search visits $19$ nodes, within
the bounds $d + 1 = 4$ and $(d + 1)(Cd + 2)/2 = 22$ for $C = 3$, and ends with the incumbent $0$. -/
example : (branchAndBound [3, 1, 0] 3 0 ⊤).1 = 19 ∧ 4 ≤ (branchAndBound [3, 1, 0] 3 0 ⊤).1 ∧
    2 * (branchAndBound [3, 1, 0] 3 0 ⊤).1 ≤ 44 ∧ (branchAndBound [3, 1, 0] 3 0 ⊤).2 = 0 := by
  have h := branchAndBound_bounds (cs := [3, 1, 0]) (by decide) (C := 3) (by decide) 3
  exact ⟨by decide, h.2.1, h.2.2, h.1⟩

/-- With the costs $1, 2$ in this order, which contain no $0$, and the depth $5$, the search visits
$13$ nodes; with the costs $0, 1$ and the depth $5$ it visits $6$ nodes. -/
example : (branchAndBound [1, 2] 5 0 ⊤).1 = 13 ∧ (branchAndBound [0, 1] 5 0 ⊤).1 = 6 :=
  ⟨by decide, branchAndBound_zero_cons [1] 5⟩

/-- With the depth $0$, the search visits one node, for every list of costs. -/
example (cs : List ℕ) : (branchAndBound cs 0 0 ⊤).1 = 1 := by
  simp [branchAndBound]

/-- With the single cost $0$, the search visits $d + 1$ nodes for every depth $d$. -/
example (d : ℕ) : (branchAndBound [0] d 0 ⊤).1 = d + 1 :=
  branchAndBound_zero_cons [] d

end CSLibExtTest.Planning.DepthFirstBranchAndBound
