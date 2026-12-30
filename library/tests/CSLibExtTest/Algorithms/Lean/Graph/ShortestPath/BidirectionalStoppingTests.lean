/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.BidirectionalStopping
import Mathlib.Tactic.NormNum

/-!
# Tests for the stopping rule of two-sided shortest-path search

* In the triangle with the costs $2$, $2$ and $3$, the path through the vertex shared by the two
  sets costs more than the distance, and the cost of the best path seen is the distance.
* In the same triangle, the stopping rule applies with $a = b = 2$: the cost of the best path seen
  is at most $a + b$ and at most the cost of every path from $0$ to $2$.
* With $\varepsilon = 1$, the cost of the best path seen exceeds $a + b$ by $1$ and the distance by
  $1$.
* When every two vertices joined by a path are joined by a shortest path and $F$ and $B$ share a
  vertex $v$ with $d(s, v) \le a$ and $d(v, t) \le b$, the cost of the best path seen is the
  distance.

The last example assumes a graph in which every two vertices joined by a path are joined by a
shortest path, the stated properties of $F$ and $B$, and the shared vertex $v$ with its two bounds;
every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.BidirectionalStopping

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.BidirectionalStopping

/-- In the triangle with the costs $2$, $2$ and $3$, the path through the shared vertex $1$ costs
$4$, more than the distance $3$, which is the cost of the best path seen. -/
example : (triangleGraph 2 2 3).shortestPathDistance 0 2 <
      (triangleGraph 2 2 3).shortestPathDistance 0 1 +
        (triangleGraph 2 2 3).shortestPathDistance 1 2 ∧
    meetingCost (triangleGraph 2 2 3) 0 2 {0, 1} {1, 2} =
      (triangleGraph 2 2 3).shortestPathDistance 0 2 := by
  obtain ⟨-, -, -, h4, h3, hμ⟩ := triangleGraph_meet
  refine ⟨?_, by rw [hμ, h3]⟩
  rw [h4, h3, EReal.coe_lt_coe_iff]
  norm_num

/-- In the triangle with the costs $2$, $2$ and $3$, the forward set $\{0, 1\}$ and the backward set
$\{1, 2\}$ at the radii $2$ satisfy the stopping rule: the cost of the best path seen is at most
$a + b = 4$ and at most the cost of every path from $0$ to $2$. -/
example (p : (triangleGraph 2 2 3).Path 0 2) :
    meetingCost (triangleGraph 2 2 3) 0 2 {0, 1} {1, 2} ≤ ((2 + 2 : ℝ) : EReal) ∧
      meetingCost (triangleGraph 2 2 3) 0 2 {0, 1} {1, 2} ≤
        ((triangleGraph 2 2 3).pathCost p : EReal) := by
  obtain ⟨hF, hB, -, -, -, hμ⟩ := triangleGraph_meet
  have hle : meetingCost (triangleGraph 2 2 3) 0 2 {0, 1} {1, 2} ≤ ((2 + 2 : ℝ) : EReal) := by
    rw [hμ, EReal.coe_le_coe_iff]
    norm_num
  exact ⟨hle, meetingCost_le_pathCost (triangleGraph 2 2 3) (by simp) (by simp) hF hB hle p⟩

/-- With $\varepsilon = 1$, in the triangle with the costs $1$, $1$ and $3$, the cost of the best
path seen is $3$, which exceeds $a + b = 2$ by $1$ and the distance $2$ by $1$. -/
example : meetingCost (triangleGraph 1 1 (2 + 1)) 0 2 {0} {2} = ((3 : ℝ) : EReal) ∧
    (triangleGraph 1 1 (2 + 1)).shortestPathDistance 0 2 = ((2 : ℝ) : EReal) := by
  obtain ⟨-, -, hμ, hd⟩ := triangleGraph_sharp (ε := 1) one_pos
  refine ⟨?_, hd⟩
  rw [hμ]
  norm_num

/-- When every two vertices joined by a path are joined by a shortest path, and the sets $F$ and
$B$ share a vertex $v$ with $d(s, v) \le a$ and $d(v, t) \le b$, the cost of the best path seen is
the distance from $s$ to $t$. -/
example {V : Type*} [Finite V] (G : CostDigraph V)
    (hmin : ∀ (u v : V) (_ : G.Path u v), ∃ q : G.Path u v, G.IsShortestPath q) {s t v : V}
    {F B : Set V} {a b : ℝ} (hs : s ∈ F) (ht : t ∈ B)
    (hF : ∀ w, G.shortestPathDistance s w < a → w ∈ F)
    (hB : ∀ w, G.shortestPathDistance w t < b → w ∈ B) (hvF : v ∈ F) (hvB : v ∈ B)
    (hva : G.shortestPathDistance s v ≤ a) (hvb : G.shortestPathDistance v t ≤ b) :
    meetingCost G s t F B = G.shortestPathDistance s t :=
  (meetingCost_eq_shortestPathDistance G hmin hs ht hF hB).2.2 v hvF hvB hva hvb

end CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.BidirectionalStopping
