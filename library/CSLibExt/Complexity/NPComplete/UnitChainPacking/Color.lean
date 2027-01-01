/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Reduction
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.NPComplete.HPFolding.Input

/-!
# From the coloring reduction to chain slots

For a graph with at least three vertices and a nonempty edge list whose endpoints
are distinct and in range, the coloring triples give an exact four-item packing
if and only if the graph is three-colorable. This is also equivalent to the existence
of a two-place schedule for the packed chains within the slot cost limit.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Cslib.Complexity.Karp

/-- Number of interior cuts for the coloring instance with `n` vertices and `m` edges. -/
def cuts (n m : ℕ) := (9 * n + 3) * m - 1

/-- Unscaled sum per bin for the coloring instance with `n` vertices and `m` edges. -/
def quota (n m : ℕ) := binTarget ((4 * n + 1) * m)

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- For at least three vertices and a nonempty list of edges with distinct endpoints
in range, the coloring list has four items per bin and total sum equal to the number
of bins times the quota. An exact packing with four items per bin exists if and only
if the graph is three-colorable. -/
theorem color_packing (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    let P := cuts n es.length
    let b := quota n es.length
    (colorItems n es).length = 4 * (P + 1) ∧ (colorItems n es).sum = (P + 1) * b ∧
      ((edgeGraph n es).Colorable 3 ↔ ExactFourBin (P + 1) b (colorItems n es)) := by
  obtain ⟨hv, heq⟩ := HPFolding.Strips.Pieces.graph_spec n es hn hm he
  have hp : cuts n es.length + 1 = (9 * n + 3) * es.length :=
    Nat.sub_add_cancel hv.pos
  dsimp only
  rw [hp]
  exact ⟨hv.count, hv.total, heq⟩

/-- On graphs with at least three vertices, at least one edge, and bounded distinct
endpoints, the packed chains admit a two-place schedule within the slot cost
limit exactly for three-colorable graphs. -/
theorem color_slots (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ p ∈ es, p.1 < n ∧ p.2 < n ∧ p.1 ≠ p.2) :
    let P := cuts n es.length
    let b := quota n es.length
    (edgeGraph n es).Colorable 3 ↔ Schedulable 2 (packedWeights P b (colorItems n es))
      (packedArcs P b (colorItems n es)) (limit P (target P b)) := by
  obtain ⟨hl, hs, hh⟩ := color_packing hn hm he
  exact hh.trans (schedulable_iff hl hs).symm

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
