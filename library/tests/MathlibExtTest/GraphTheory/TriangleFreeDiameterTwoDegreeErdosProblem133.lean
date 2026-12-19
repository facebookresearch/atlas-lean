/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133

/-!
# Tests for the Boolean flip construction for Erdős Problem 133

At `k = 2`, we enumerate the five neighbours of one vertex, check that they are independent,
and exhibit two different kinds of length-two paths. At `k = 1`, two vertices have neither an
edge nor a common neighbour. We also check the construction at nonsquare order 17.
-/

namespace MathlibExtTest.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133

open MathlibExt.GraphTheory
open TriangleFreeDiameterTwoDegreeErdosProblem133Wanted

private abbrev Block := Bool × Fin 2
private abbrev a : Block := (false, 0)
private abbrev b : Block := (true, 0)
private abbrev c : Block := (false, 1)
private abbrev d : Block := (true, 1)

private def expected : Finset (Block × Block) := {(b, b), (b, c), (b, d), (c, b), (d, b)}

private theorem neighbors : (flipGrid 2).neighborSet (a, a) = (↑expected : Set (Block × Block)) := by
  have h : ∀ y : Block × Block, (flipGrid 2).Adj (a, a) y ↔ y ∈ expected := by
    simp only [flipGrid_adj_iff]
    decide
  exact Set.ext h

-- Count the explicit neighbours, not via the general degree theorem.
example : ((flipGrid 2).neighborSet (a, a)).ncard = 5 := by
  rw [neighbors, Set.ncard_coe_finset]
  decide

-- Check that no triangle passes through this vertex by testing its computed neighbourhood.
example : ∀ x ∈ (flipGrid 2).neighborSet (a, a),
    ∀ y ∈ (flipGrid 2).neighborSet (a, a), ¬ (flipGrid 2).Adj x y := by
  rw [neighbors]
  simp only [Finset.mem_coe, flipGrid_adj_iff]
  decide

-- One coordinate flips, the other stays fixed: the common neighbour uses the spare index.
example : ¬ (flipGrid 2).Adj (a, a) (b, a) ∧
    (flipGrid 2).Adj (a, a) (c, b) ∧ (flipGrid 2).Adj (c, b) (b, a) := by
  simp only [flipGrid_adj_iff]
  decide

-- Neither coordinate flips: the common neighbour uses a flip from each endpoint.
example : ¬ (flipGrid 2).Adj (a, a) (c, c) ∧
    (flipGrid 2).Adj (a, a) (b, d) ∧ (flipGrid 2).Adj (b, d) (c, c) := by
  simp only [flipGrid_adj_iff]
  decide

example : ¬ ((flipGrid 1).Adj ((false, 0), (false, 0)) ((true, 0), (false, 0)) ∨
    ∃ z, (flipGrid 1).Adj ((false, 0), (false, 0)) z ∧
      (flipGrid 1).Adj z ((true, 0), (false, 0))) := by
  simp only [flipGrid_adj_iff]
  decide

example : ¬ triangleFreeDiameterTwoDegreeSuperSqrt :=
  triangleFreeDiameterTwoDegreeSuperSqrt_refuted

-- One added twin raises the order from 16 to 17 while preserving both graph properties.
example : ∃ G : SimpleGraph (Fin 17), G.CliqueFree 3 ∧
    (∀ x y, x ≠ y → G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y) ∧
    ∀ v, (G.neighborSet v).ncard ≤ 10 := by
  simpa using exists_flipGrid_with_twins (k := 2) (n := 17) (by decide) (by decide) (by decide)

example : triangleFreeDiameterTwoDegreeOrderSqrt :=
  triangleFreeDiameterTwoDegreeOrderSqrt_holds

end MathlibExtTest.GraphTheory.TriangleFreeDiameterTwoDegreeErdosProblem133
