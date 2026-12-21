/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ZarankiewiczPairBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

-- The seven translates of {0, 1, 3} modulo seven give the Fano plane. This attains the
-- integral critical point, far below the many-column threshold of 21 columns.
private def fano (j : Fin 7) : Finset (Fin 7) := {j, j + 1, j + 3}

example : zarankiewicz 7 7 2 2 = 21 := by
  change zarankiewicz 7 7 2 2 = 7 * 3
  apply (zarankiewicz_fourCycle_eq_iff_design (by decide) (by decide) (by decide)).mpr
  exact ⟨fano, by decide +kernel, by decide +kernel⟩

-- Five triples on six points would require (6-1)/(3-1) blocks per point, not an integer.
-- The bound of 15 misses by exactly one: four triples and a pair realize 14.
private def packing : Fin 5 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {0, 5}]

example : zarankiewicz 6 5 2 2 = 14 := by
  have strict := zarankiewicz_lt_of_replication_obstruction (m := 6) (n := 5) (k := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have low := sum_card_le_zarankiewicz_of_pair_cap packing 1 (by decide +kernel) (by decide +kernel)
  have total : ∑ j, (packing j).card = 14 := by decide +kernel
  rw [total, Fintype.card_fin, Fintype.card_fin] at low
  change 14 ≤ zarankiewicz 6 5 2 2 at low; omega

-- Repeated pair columns really matter for K₂,₄. On four rows there are six pairs;
-- after three copies of each, every additional singleton column adds exactly one edge.
example (n : ℕ) (hn : 18 ≤ n) : zarankiewicz 4 n 2 4 = n + 18 :=
  zarankiewicz_eq_of_many_columns (t := 3) (by decide) (by decide) hn

-- Incidence bounds for fixed sides must not be mistaken for ordinary containment.
-- Two copies of a four-point block meet the point-pair cap of 2, but violate the dual cap.
example : let B : Fin 2 → Finset (Fin 4) := fun _ => univ
    (∀ x y : Fin 4, x ≠ y → #{j | x ∈ B j ∧ y ∈ B j} ≤ 2) ∧ (B 0 ∩ B 1).card > 2 := by
  decide +kernel

-- At a noncritical point Roman's linear bound can be exact with *two different* column
-- sizes. The four triples of the packing leave precisely the pairs 05, 14, and 23 unused.
private def mixed : Fin 7 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {0, 5}, {1, 4}, {2, 3}]

example : zarankiewicz 6 7 2 2 = 18 := by
  have lower := sum_card_le_zarankiewicz_of_pair_cap mixed 1 (by decide +kernel) (by decide +kernel)
  have upper := zarankiewicz_roman_pair_le 6 7 1 2
  have total : ∑ j, (mixed j).card = 18 := by decide +kernel
  rw [total, Fintype.card_fin, Fintype.card_fin] at lower
  change 18 ≤ zarankiewicz 6 7 2 2 at lower
  change 4 * zarankiewicz 6 7 2 2 ≤ 72 at upper; omega
