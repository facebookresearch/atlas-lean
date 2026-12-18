/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.LoopFlippingSymmetries

/-! # Enumeration and boundary tests for loop-flipping parameter symmetries -/

namespace DomainsTest.Biology.Biophysics.LoopFlippingSymmetries

open Domains.Biology.Biophysics.LoopFlippingSymmetries

-- The step counts in the census are signed, ordered, and independently bounded.
private theorem orderedCensus : census.length = 200 ∧ census.toFinset.card = 200 := by decide +kernel

-- Lemma 1 must reverse all three signs, switch both sides, and not exchange the loops.
private theorem signedMirror : (diagram .R .L .neg 2 (-1)).mirror = diagram .L .R .pos (-2) 1 := by decide

-- The two generators of the preserving action do not commute.
private theorem noncommutingGenerators : let c := diagram .R .R .pos 0 1
    (DihedralGroup.r 1 * .sr 0 : DihedralGroup 4) • c = diagram .L .R .pos (-1) 1 ∧
    (DihedralGroup.sr 0 * .r 1 : DihedralGroup 4) • c = diagram .R .L .pos 0 0 := by decide

-- The off-diagonal includes eight distinct entries; on the diagonal exchange fixes RR.
private theorem diagonalOrbits : (family .pos (-1) 0).card = 8 ∧ (family .pos 0 0).card = 4 ∧
    (diagram .R .R .pos 0 0).boundedOrbit.card = 2 := by decide

-- This is why the group of order sixteen is not an action on the 200-element subtype.
private theorem boundaryEscape : let c := diagram .R .R .pos (-2) (-2)
    c.InCensus ∧ ¬ ((DihedralGroup.r 1 : DihedralGroup 4) • c).InCensus ∧
    ((DihedralGroup.r 1 : DihedralGroup 4) • c).knot = some (.positive 5 1) := by decide

-- The four right-handed trefoil diagrams singled out in the paper are in a single family.
private theorem trefoilFamily : family .pos 0 0 = {diagram .R .R .pos 0 0, diagram .R .L .pos 0 (-1),
    diagram .L .R .pos (-1) 0, diagram .L .L .pos (-1) (-1)} ∧
    (diagram .R .R .pos 0 0).knot = some (.positive 3 1) := by decide

-- The signs of chiral knots are not the signs of the red–black crossing.
private theorem chiralityNotCrossing : (diagram .R .R .neg 2 (-1)).knot = some (.positive 6 1) ∧
    (diagram .L .L .pos (-2) 1).knot = some (.negative 6 1) := by decide

-- The figure-eight is achiral, but its configurations are not fixed by reflection.
private theorem achiralNotFixed : let c := diagram .R .R .pos (-1) 0
    c.mirror ≠ c ∧ c.knot = some (.achiral 4 1) ∧ c.mirror.knot = c.knot := by decide

-- These are different orbits with the same knot type. A knot label is not an orbit key.
private theorem differentOrbitsSameKnot : let c := diagram .R .R .pos 0 (-2)
    let d := diagram .R .R .neg 0 2
    c.knot = some (.positive 5 2) ∧ c.knot = d.knot ∧ c.fullKey ≠ d.fullKey := by decide

-- No knot identification is extrapolated for an orbit missing from Table 1.
private theorem outsideTable : (diagram .R .L .pos 15 (-30)).knot = none := by decide

private def countKnot (k : KnotLabel) : ℕ := (census.filter (fun c => c.knot == some k)).length

-- Each Table 1 row, in publication order; the unknot is not a row of that table.
private theorem publishedRows : [KnotLabel.positive 3 1, .achiral 4 1, .positive 5 1, .positive 5 2,
    .positive 6 1, .positive 6 2, .achiral 6 3, .positive 7 2, .positive 7 5,
    .positive 7 6, .positive 7 7, .positive 8 8, .positive 8 14, .positive 9 23,
    .achiral 0 1].map countKnot = [12, 16, 5, 12, 8, 8, 8, 4, 4, 4, 4, 2, 4, 1, 40] := by
  decide +kernel

-- Table 1 of Flapan, He and Wong lists the RR, RL, LR and LL columns in this order.
-- Each tuple below is a printed (crossing, red twists, green twists), not a normalized orbit key.
private def sourceCells (rr rl lr ll : List (Crossing × ℤ × ℤ)) : List Configuration :=
  let column (x y : Side) := List.map (fun (t : Crossing × ℤ × ℤ) => diagram x y t.1 t.2.1 t.2.2)
  column .R .R rr ++ column .R .L rl ++ column .L .R lr ++ column .L .L ll

private def tableOneRows : List (KnotLabel × List Configuration) := [
  (.positive 3 1, sourceCells
    [(.pos, 0, 0), (.neg, 1, -2), (.neg, -2, 1), (.neg, 2, 2)]
    [(.pos, 0, -1), (.neg, -2, 0), (.neg, 2, 1)]
    [(.pos, -1, 0), (.neg, 0, -2), (.neg, 1, 2)]
    [(.pos, -1, -1), (.neg, 1, 1)]),
  (.achiral 4 1, sourceCells
    [(.pos, 0, -1), (.pos, -1, 0), (.neg, 1, 2), (.neg, 2, 1)]
    [(.pos, -1, -1), (.neg, 1, 1), (.neg, 2, 0), (.pos, 0, -2)]
    [(.pos, -1, -1), (.neg, 1, 1), (.pos, -2, 0), (.neg, 0, 2)]
    [(.neg, 0, 1), (.neg, 1, 0), (.pos, -1, -2), (.pos, -2, -1)]),
  (.positive 5 1, sourceCells
    [(.pos, -2, -2), (.neg, 0, 0)] [(.neg, 0, -1)] [(.neg, -1, 0)] [(.neg, -1, -1)]),
  (.positive 5 2, sourceCells
    [(.pos, 0, -2), (.pos, -2, 0), (.neg, 0, 2), (.neg, 2, 0)]
    [(.neg, 0, 1), (.pos, -2, -1), (.neg, 2, -1)]
    [(.neg, 1, 0), (.pos, -1, -2), (.neg, -1, 2)]
    [(.neg, -1, 1), (.neg, 1, -1)]),
  (.positive 6 1, sourceCells
    [(.neg, -1, 2), (.neg, 2, -1)] [(.neg, -1, 1), (.neg, 2, -2)]
    [(.neg, 1, -1), (.neg, -2, 2)] [(.neg, 1, -2), (.neg, -2, 1)]),
  (.positive 6 2, sourceCells
    [(.neg, 0, -1), (.neg, -1, 0)] [(.neg, -1, -1), (.neg, 0, -2)]
    [(.neg, -1, -1), (.neg, -2, 0)] [(.neg, -1, -2), (.neg, -2, -1)]),
  (.achiral 6 3, sourceCells
    [(.pos, 1, -2), (.pos, -2, 1)] [(.pos, -2, 0), (.neg, 0, 2)]
    [(.pos, 0, -2), (.neg, 2, 0)] [(.neg, -1, 2), (.neg, 2, -1)]),
  (.positive 7 2, sourceCells
    [(.neg, 2, -2), (.neg, -2, 2)] [(.neg, -2, 1)] [(.neg, 1, -2)] []),
  (.positive 7 5, sourceCells
    [(.neg, 0, -2), (.neg, -2, 0)] [(.neg, -2, -1)] [(.neg, -1, -2)] []),
  (.positive 7 6, sourceCells
    [(.pos, 2, -2), (.pos, -2, 2)] [(.pos, -2, 1)] [(.pos, 1, -2)] []),
  (.positive 7 7, sourceCells
    [(.pos, 2, 2)] [(.pos, 2, 1)] [(.pos, 1, 2)] [(.pos, 1, 1)]),
  (.positive 8 8, sourceCells [] [(.neg, -2, 2)] [(.neg, 2, -2)] []),
  (.positive 8 14, sourceCells
    [(.neg, -1, -2), (.neg, -2, -1)] [(.neg, -2, -2)] [(.neg, -2, -2)] []),
  (.positive 9 23, sourceCells [(.neg, -2, -2)] [] [] [])]

-- Equality of sets checks both that each printed configuration is correctly labeled and that no
-- other census configuration receives that label. Equal-size rows remain distinguishable.
private theorem publishedMembership : ∀ row ∈ tableOneRows,
    (census.filter (fun c => c.knot == some row.1)).toFinset = row.2.toFinset := by
  decide +kernel

private theorem negativeCounts : countKnot (.negative 3 1) = 12 ∧ countKnot (.negative 5 2) = 12 := by decide +kernel

-- Independent enumeration of parameter equivalence classes meeting the census, with both
-- distinct orders of step 3 retained; no claim about kinetic equivalence is involved.
private theorem distinctStepOrders : let paths := census.flatMap fun c => [(c, StepOrder.flipFirst), (c, StepOrder.threadFirst)]
    paths.length = 400 ∧ (paths.map fun p => (p.1.fullKey, p.2)).toFinset.card = 42 := by
  decide +kernel

-- The actual action on the bounded subtype has order four. Applying both bits must
-- exchange the loops, reflect them, and stay inside the two-twist bound.
private theorem boundedAction : Nat.card CensusSymmetry = 4 ∧
    let c : {z : Configuration // z.InCensus} := ⟨diagram .R .L .pos 2 (-1), by decide⟩
    ((Multiplicative.ofAdd (1, 1) : CensusSymmetry) • c).val = diagram .R .L .neg 1 (-2) :=
  ⟨IsKleinFour.card_four, rfl⟩

end DomainsTest.Biology.Biophysics.LoopFlippingSymmetries
