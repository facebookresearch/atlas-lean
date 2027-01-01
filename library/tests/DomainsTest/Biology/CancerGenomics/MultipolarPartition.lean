/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultipolarPartition

/-! # Tests for distinct-pole chromosome partition -/

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.CancerGenomics.MultipolarPartition

namespace DomainsTest.Biology.CancerGenomics.MultipolarPartition

-- Independent enumeration: all nine ordered allocations of two homologs to three poles.
-- Rows list all valid pairs, not the probabilities asserted by the model.
private def placements : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}

example : polePairs 3 = placements := by decide

example : (polePairs 1).card = 0 := by decide

example : ((placements ×ˢ placements).filter fun ab => 2 ∉ ab.1 ∧ 2 ∉ ab.2).card = 1 := by decide

example : ((placements ×ˢ placements).filter fun ab => (2 ∈ ab.1) ≠ (2 ∈ ab.2)).card = 4 := by
  decide

-- Reusing the same random placement for both homologs has the right marginal,
-- but a different zero-hit frequency and no one-hit outcomes.
example : 3 * (placements.filter fun s => 2 ∉ s).card ≠
    ((placements ×ˢ placements).filter fun ab => 2 ∉ ab.1 ∧ 2 ∉ ab.2).card := by decide

example : ∀ s ∈ placements, ∃ d : Fin 3, d ∉ s := by decide

example : (rowMeasure 3 2).real {x | hitCount 2 x = 0} = 1 / 9 := by
  rw [nullisomy_probability (by decide)]
  norm_num

example : (rowMeasure 3 2).real {x | hitCount 2 x = 1} = 4 / 9 := by
  rw [monosomy_probability (by decide) _]
  norm_num

-- Distinct poles force a hit at each daughter when p = 2. For one homolog the
-- zero exponent in the monosomy mass must evaluate to one, not zero.
example : (rowMeasure 2 1).real {x | hitCount 0 x = 1} = 1 := by
  rw [monosomy_probability (by decide) _]
  norm_num

example : (rowMeasure 2 2).real {x | hitCount 1 x = 1} = 0 := by
  rw [monosomy_probability (by decide) _]
  norm_num

example : (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0, 1} x} = 15 / 16 := by
  rw [atLeastOne_probability (by decide), typeChance_nullisomy_or_monosomy (by decide) 2]
  norm_num

-- For two types the one-type disjoint union does not make the two at-least-once events
-- disjoint: one chromosome type can have zero hits while another has one.
example : (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0, 1} x} ≠
    (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {0} x} +
      (allocationMeasure 4 2 2).real {x | 1 ≤ affectedCount 1 {1} x} := by
  simp only [atLeastOne_probability (p := 4) (by decide),
    typeChance_monosomy (p := 4) (by decide) 2,
    typeChance_nullisomy_or_monosomy (p := 4) (by decide) 2]
  have h0 : (typeChance (p := 4) (by decide) 2 1 {0} : ℝ) = ((4 - 2) / 4 : ℝ) ^ 2 :=
    nullisomy_probability (by decide) 2 1
  rw [h0]
  norm_num

example : (allocationMeasure 3 2 0).real {x | 1 ≤ affectedCount 0 {1} x} = 0 := by
  rw [atLeastOne_probability (by decide)]
  norm_num

-- An empty row is the unique allocation on zero homologs, so it cannot give one hit.
example {p : ℕ} (d : Fin p) (x : Fin 0 → Finset (Fin p)) : hitCount d x = 0 := by
  have h : {i : Fin 0 | d ∈ x i} = ∅ := Set.ext fun i => i.elim0
  simp [hitCount, h]

example {p : ℕ} (hp : 2 ≤ p) (d : Fin p) :
    (rowMeasure p 0).real {x | hitCount d x = 1} = 0 ∧
      (rowMeasure p 0).real {x | hitCount d x = 0 ∨ hitCount d x = 1} = 1 := by
  rw [monosomy_probability hp 0, nullisomy_or_monosomy_probability hp 0]
  simp

-- Every type qualifies for zero-or-one, but no type qualifies for exactly one hit.
example (d : Fin 3) :
    (allocationMeasure 3 0 2).real {x | 1 ≤ affectedCount d {1} x} = 0 ∧
      (allocationMeasure 3 0 2).real {x | 1 ≤ affectedCount d {0, 1} x} = 1 := by
  simp only [atLeastOne_probability (p := 3) (by decide),
    typeChance_monosomy (p := 3) (by decide) 0,
    typeChance_nullisomy_or_monosomy (p := 3) (by decide) 0]
  norm_num

end DomainsTest.Biology.CancerGenomics.MultipolarPartition
