/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.HamiltonicityGameCriticalBias
import Mathlib.Tactic

/-!
# Tests for the Hamiltonicity game

On a singleton board Breaker's opening exhausts the board at positive bias, whereas
at zero bias Maker can take the unique element. The empty edge set on one vertex
meets the Hamiltonicity target by the singleton convention.
-/

open MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

example : ¬ MakerWinsBreakerFirst ({0} : Finset ℕ) 1 (fun s => 0 ∈ s) := by
  intro h
  have hf := h {0} Finset.Subset.rfl (by simp)
  cases hf with
  | terminal _ _ _ won => simp at won
  | move _ _ e he _ => simp [freeElems] at he

example : MakerWinsBreakerFirst ({0} : Finset ℕ) 0 (fun s => 0 ∈ s) := by
  intro first _ h
  have : first = ∅ := Finset.card_eq_zero.mp (by simpa using h)
  subst first
  refine .move _ _ 0 (by simp [freeElems]) fun A hA _ => ?_
  exact .terminal _ _ (by simp [freeElems]) (by simp)

example : HamiltonianTarget 1 ∅ := by
  intro h
  exact (h (by simp)).elim

-- Only the other endpoint of a non-loop edge belongs to the external neighbourhood.
example {n : ℕ} {x y : Fin n} (h : x ≠ y) : outside {s(x, x), s(x, y)} {x} = {y} := by
  classical
  ext z
  simp [outside, SimpleGraph.fromEdgeSet_adj, h]
  grind
