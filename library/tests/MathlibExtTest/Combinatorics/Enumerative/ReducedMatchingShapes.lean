/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ReducedMatchingSeries
import MathlibExt.Combinatorics.Enumerative.ReducedMatchingShapes
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Tactic.NormNum

/-! # Finite examples for reduced matching shapes -/

set_option autoImplicit false

namespace ReducedMatchingShape

-- The nesting is separated by a gap before deletion. Collapsing first alone
-- would miss this stack; the final arc is short even though both inputs are not.
private def separated : Diagram := ⟨6, {(0, 5), (2, 4)}⟩

example : separated.arcs ∈ structures 2 1 6 := by
  simp only [structures, diagrams, Finset.mem_filter, Finset.mem_powerset]
  decide +kernel
example : ¬ Canonical 2 separated.arcs := by decide +kernel
example : core separated = separated := by decide +kernel
example : deleteIsolates separated = ⟨4, {(0, 3), (1, 2)}⟩ := by decide +kernel
example : shape separated = ⟨2, {(0, 1)}⟩ := by decide +kernel

-- For a core alone the isolated vertices survive, even outside the stack.
private def deepStack : Diagram := ⟨9, {(1, 7), (2, 6), (3, 5)}⟩

example : Canonical 3 deepStack.arcs ∧ ¬ Canonical 4 deepStack.arcs := by decide +kernel
example : stackEnds deepStack.arcs = {(3, 5)} := by decide +kernel
example : core deepStack = ⟨5, {(1, 3)}⟩ := by decide +kernel
example : shape deepStack = ⟨2, {(0, 1)}⟩ := by decide +kernel
example : shape ⟨3, ∅⟩ = ⟨0, ∅⟩ := by decide +kernel

-- Two crossing arcs have no short arc, while nesting is not crossing.
private def crossed : Finset Arc := {(0, 2), (1, 3)}

example : ¬ Noncrossing 2 crossed ∧ Noncrossing 3 crossed := by decide +kernel
example : crossed ∈ shapes 3 4 ∧ shortArcs crossed = 0 := by decide +kernel
example : ¬ IsPartialMatching {(0, 2), (2, 4)} := by decide +kernel
example : (⟨4, crossed⟩ : Diagram) ∈ realized 3 1 4 := by decide +kernel

-- Structures exclude adjacent endpoints; shapes need not. Raising the stack
-- bound from one to two delays the first nonempty shape to length five.
example : ({(0, 1)} : Finset Arc) ∉ structures 2 1 2 := by decide +kernel
example : ({(0, 1)} : Finset Arc) ∈ shapes 2 2 := by decide +kernel
example : realizedCount 2 2 4 = 1 ∧ realizedCount 2 2 5 = 2 := by decide +kernel

-- Matchings and shapes count different things. Of the two noncrossing perfect
-- matchings on four vertices, the nested one has a stack of size two.
example : matchingCount 2 2 = 2 ∧ shapeCount 2 2 = 1 := by decide +kernel
example : markedMatchingCount 2 2 1 = 1 ∧ markedShapeCount 2 2 1 = 0 ∧
    markedShapeCount 2 2 2 = 1 := by decide +kernel
example : matchingCount 2 0 = 1 ∧ markedShapeCount 2 0 0 = 1 := by decide +kernel

-- Count images, not representatives: both single arcs in different positions
-- give the same output. Each list is indexed by original length, starting at 0.
example : (List.range 5).map (realizedCount 2 1) = [1, 1, 1, 2, 2] := by decide +kernel

-- Counterfactual control: allow adjacent endpoints in the input only here.
private def withAdjacent (n : ℕ) : ℕ :=
  ((diagrams 2 n 1).image fun a => shape ⟨n, a⟩).card

example : (List.range 5).map withAdjacent = [1, 1, 2, 2, 3] := by decide +kernel

example : markedShapeCount 2 0 1 = 0 := by decide +kernel

example : (PowerSeries.coeff 2 (marked (markedShapeCount 2))).coeff 2 = 1 := by
  rw [coeff_marked, ite_eq_left (by decide), show markedShapeCount 2 2 2 = 1 by decide +kernel]
  rfl

example : PowerSeries.HasSubst (inner (PowerSeries.X : PowerSeries (Polynomial ℚ)) marker) :=
  inner_hasSubst (by simp) _

example (σ : ℕ) (hσ : 1 ≤ σ) :
    PowerSeries.HasSubst (inner ((PowerSeries.X : PowerSeries ℚ) ^ (2 * σ)) PowerSeries.X) :=
  inner_hasSubst (by simp [show 2 * σ ≠ 0 by omega]) _

example : exponent 2 = 3 / 2 ∧ rho 2 ^ 2 = 1 / 4 ∧ mu 2 = 1 / 3 := by
  norm_num [rho, mu, exponent]

-- The crossing relation on raw pairs agrees with that of the oriented chord model.
open MathlibExt.Combinatorics.RandomChordCrossings in
example (u v : Chord ℕ) (h : Cross (u.left, u.right) (v.left, v.right)) :
    Cross (v.left, v.right) (u.left, u.right) :=
  (cross_iff_interleaved v u).2 (interleaved_symm ((cross_iff_interleaved u v).1 h))

-- A zero value assigned to a divergent sum cannot certify extension from a disc.
example (f : PowerSeries ℚ) {r : ℝ} {z w : ℂ} (hz : ‖z‖ < r)
    (h : ¬ Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℚ) : ℂ) * z ^ n‖)) :
    ¬ ExtendsAcross f r w := fun he => h (he.1.2 z hz)

example (f : PowerSeries ℚ) (w : ℂ) : ¬ ExtendsAcross f 0 w := fun he => lt_irrefl _ he.1.1

example : ExtendsAcross 0 1 1 := by
  refine ⟨⟨zero_lt_one, fun z _ => ?_⟩, norm_one, 1, fun _ => 0, zero_lt_one,
    differentiableOn_const 0, ?_⟩
  · simp
  · intro z _ _
    simp [seriesValue]

end ReducedMatchingShape
