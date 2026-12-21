/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.RotationMap

/-- The `5`-cycle as a rotation map: label `false` steps forward and arrives with label `true`,
label `true` steps backward and arrives with label `false`. -/
def cycle5 : RotationMap (Fin 5) Bool where
  rot p := if p.2 then (p.1 - 1, false) else (p.1 + 1, true)
  rot_rot p := by
    obtain ⟨v, b⟩ := p
    cases b <;> simp

/-- The perfect matching on two vertices, a rotation map on `Bool` with one label. -/
def swap2 : RotationMap Bool Unit where
  rot p := (!p.1, ())
  rot_rot p := by simp

/-- Squaring follows two edges: from `0`, forward twice reaches `2`, arriving with labels
`(true, true)`. -/
example : cycle5.square.rot (0, (false, false)) = (2, (true, true)) := by decide

/-- The zig-zag product takes a step in the small graph, a step in the big graph, and a second
step in the small graph: from `(0, false)`, the small step moves to label `true`, the big step goes
backward to `4` and arrives with label `false`, and the second small step moves to `true`. -/
example : (cycle5.zigzag swap2).rot ((0, false), ((), ())) = ((4, true), ((), ())) := by decide

/-- Non-vacuity of the `(N, D, λ)` predicate on non-trivial multigraphs: the `5`-cycle, its square
and its zig-zag product with the perfect matching are `(N, D, 1)`-graphs, and squaring preserves
the predicate. -/
example : cycle5.IsNDLambdaGraph 1 := isNDLambdaGraph_one cycle5

example : cycle5.square.IsNDLambdaGraph (1 ^ 2) := (isNDLambdaGraph_one cycle5).square

example : (cycle5.zigzag swap2).IsNDLambdaGraph 1 := isNDLambdaGraph_one _

/-- The rows of the adjacency matrix of the `5`-cycle sum to `2`. -/
example : cycle5.adjMatrix.mulVec (1 : Fin 5 → ℝ) = (2 : ℝ) • (1 : Fin 5 → ℝ) := by
  simpa using adjMatrix_mulVec_one cycle5

/-- The derandomized square of the `5`-cycle by the perfect matching on its two labels takes two
`G`-steps correlated by one `H`-step: from `0` with label `false`, the first step goes forward to
`1` and arrives with label `true`, the matching turns that label into `false`, and the second step
goes forward again to `2`, arriving with label `true`. -/
example : (RozenmanVadhan.derandomized_square (Fin 5) Bool Unit cycle5 swap2).1.rot
    (0, (false, ())) = (2, (true, ())) := by
  decide

/-- From `0` with label `true`, both steps go backward: the walk reaches `3`, arriving with label
`false`. -/
example : (RozenmanVadhan.derandomized_square (Fin 5) Bool Unit cycle5 swap2).1.rot
    (0, (true, ())) = (3, (false, ())) := by
  decide

/-- The rotation law of the derandomized square, read off its defining property. -/
example (v : Fin 5) (i : Bool) :
    (RozenmanVadhan.derandomized_square (Fin 5) Bool Unit cycle5 swap2).1.rot (v, (i, ())) =
      ((cycle5.rot ((cycle5.rot (v, i)).1, (swap2.rot ((cycle5.rot (v, i)).2, ())).1)).1,
        ((cycle5.rot ((cycle5.rot (v, i)).1, (swap2.rot ((cycle5.rot (v, i)).2, ())).1)).2,
          (swap2.rot ((cycle5.rot (v, i)).2, ())).2)) :=
  (RozenmanVadhan.derandomized_square (Fin 5) Bool Unit cycle5 swap2).2 v i ()

end MathlibExtTest.Combinatorics.RotationMap
