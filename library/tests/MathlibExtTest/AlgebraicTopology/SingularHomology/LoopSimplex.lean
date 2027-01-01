/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.LoopSimplex

/-!
# Tests for singular simplices of loops

Boundaries of integral chains in low degree, simplices with the same proper faces, and the singular
simplices of constant and of homotopic loops.
-/

open CategoryTheory Simplicial SSet AlgebraicTopology Topology.Homotopy

universe u

namespace MathlibExtTest.LoopSimplex

variable {X : SSet.{u}} {Y : TopCat.{u}} {y : Y} {n : ℕ}

example (x : X _⦋1⦌) : X.integralChainComplex.d 1 0 (simplexChain x) =
    simplexChain (X.δ 0 x) - simplexChain (X.δ 1 x) := by
  rw [d_simplexChain, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Any two vertices have the same proper faces. -/
example (x x' : X _⦋0⦌) : SameFaces x x' := fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- Edges with the same proper faces have the same endpoints. -/
example (x x' : X _⦋1⦌) (h : SameFaces x x') : X.δ 0 x = X.δ 0 x' ∧ X.δ 1 x = X.δ 1 x' :=
  ⟨h (SimplexCategory.δ 0) one_pos, h (SimplexCategory.δ 1) one_pos⟩

/-- Edges with different endpoints do not have the same proper faces. -/
example (x x' : X _⦋1⦌) (h : X.δ 0 x ≠ X.δ 0 x') : ¬ SameFaces x x' :=
  fun H => h (H (SimplexCategory.δ 0) one_pos)

example : loopSimplex (GenLoop.const : GenLoop (Fin n) Y y) = constSimplex y n :=
  loopSimplex_const

/-- The faces of the singular simplex of a loop are the constant simplex at the base point. -/
example (p : GenLoop (Fin (n + 1)) Y y) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj Y).δ i (loopSimplex p) =
      (TopCat.toSSet.obj Y).δ i (constSimplex y (n + 1)) :=
  sameFaces_loopSimplex p (SimplexCategory.δ i) (Nat.lt_succ_self n)

/-- A null-homotopic loop bounds, relative to the constant simplex. -/
example (p : GenLoop (Fin n) Y y) (h : GenLoop.Homotopic p GenLoop.const) :
    ∃ c, (TopCat.toSSet.obj Y).integralChainComplex.d (n + 1) n c =
      simplexChain (loopSimplex p) - simplexChain (constSimplex y n) :=
  loopSimplex_const (n := n) (y := y) ▸ exists_d_eq_loopSimplex_sub h

end MathlibExtTest.LoopSimplex
