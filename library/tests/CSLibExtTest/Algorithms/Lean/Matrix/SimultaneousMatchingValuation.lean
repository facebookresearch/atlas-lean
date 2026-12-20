/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.SimultaneousMatchingValuation
import Mathlib.Tactic

/-!
# A fixed integer table for all two-by-two masks

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.2, Example 3.6, pp. 53–54, discusses fixed valuations for
decision. The numerical cancellation example and the deletion result below are checked here.
-/

open Finset Cslib.SimultaneousMatchingValuation

namespace CSLibExtTest.SimultaneousMatchingValuation

/-- **Cancellation and matching recovery on two-by-two masks.** Give the upper left edge
weight two and every other ambient edge weight one over the integers. This distinguishes
all sixteen masks. On the complete graph, scanning edges in row-major order returns the
anti-diagonal using five queries. Using weight one everywhere instead gives determinant zero
on that same input despite its two perfect matchings.

Source: S. P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §§2.1 and 3.2, Algorithm 2.7, p. 16, and Example 3.6, pp. 53–54,
explain single-graph testing and fixed tables. The particular small table and trace length
are computed here, not given in the book. -/
public theorem two_by_two :
    let v (e : Fin 2 × Fin 2) : ℤ := if e = (0, 0) then 2 else 1
    let es : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
    let ok (G : Finset (Fin 2 × Fin 2)) := decide ((full G).det v ≠ 0)
    (∀ G, ok G = true ↔ (full G).Match) ∧
      (full es.toFinset).det (fun _ ↦ (1 : ℤ)) = 0 ∧
      (recover ok es).1 = some {(0, 1), (1, 0)} ∧ (recover ok es).2.length = 5 := by
  intro v es ok
  let w (G : Finset (Fin 2 × Fin 2)) (i j : Fin 2) := if (i, j) ∈ G then v (i, j) else 0
  let calcD (G : Finset (Fin 2 × Fin 2)) := decide (w G 0 0 * w G 1 1 - w G 0 1 * w G 1 0 ≠ 0)
  have he : ok = calcD := by
    funext G; change decide ((Matrix.of (w G)).det ≠ 0) = _
    rw [Matrix.det_fin_two]; rfl
  rw [he]
  refine ⟨?_, ?_, by decide +kernel⟩
  · change ∀ G : Finset (Fin 2 × Fin 2), calcD G = true ↔
        ∃ σ : Equiv.Perm (Fin 2), ∀ j, (σ j, j) ∈ G
    decide +kernel
  · change (Matrix.of (fun i j : Fin 2 ↦ if (i, j) ∈ es.toFinset then (1 : ℤ) else 0)).det = 0
    rw [Matrix.det_fin_two]; decide

end CSLibExtTest.SimultaneousMatchingValuation
