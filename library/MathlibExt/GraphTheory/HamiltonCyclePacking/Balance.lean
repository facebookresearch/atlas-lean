/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Compose

import Mathlib.Tactic

/-!
# The set of available pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The complete board contains precisely the pairs of distinct vertices. -/
theorem mem_completeBoard {n : ℕ} {x y : Fin n} : s(x, y) ∈ completeBoard n ↔ x ≠ y := by
  rw [completeBoard, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]

/-- Every pair on the complete board is off the diagonal. -/
theorem not_isDiag_of_mem_completeBoard {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ completeBoard n) :
    ¬ e.IsDiag := by
  induction e with | _ x y
  rw [Sym2.mk_isDiag_iff]
  exact mem_completeBoard.mp he

/-- For a fixed vertex, at most one partner gives a pair outside the complete board. -/
theorem card_not_mem_completeBoard {n : ℕ} (v : Fin n) : #{x | s(v, x) ∉ completeBoard n} ≤ 1 :=
  card_le_one.mpr fun x hx y hy => by
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    rw [mem_completeBoard, not_not] at h1 h2
    rw [← h1, ← h2]

end MathlibExt.GraphTheory.HamiltonCyclePacking
