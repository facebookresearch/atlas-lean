/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.CollisionSeedObstruction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Parallel edges and the two alternatives in the seed bound

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.4(3), p. 205, hints at selecting adjacent rows. The examples
here check the labeled-incidence argument and the need for a minimum of two scales. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace CollisionSeedObstructionTest

open MathlibExt.InformationTheory.CollisionSeedObstruction Finset

/-- **Four labeled hits but only two adjacent rows.** Each of six rows duplicates its endpoint
on both seeds. Every one of four output columns is hit, but none is hit by three distinct
rows. Nevertheless the first three rows send four of their six pairs to column zero; their
output has collision $5/9$, strictly above the one-bit cutoff $2/4$. Padding incident rows is
essential for the witness rather than insisting on three rows all incident to one column.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.4(3), p. 205, suggests choosing a test set. This finite
multiedge example and the exact collision calculation are supplied here. -/
theorem multiedges :
    let E := fun (x : Fin 6) (_ : Bool) ↦ (if x.val < 2 then 0 else if x.val < 4 then 1
      else if x.val = 4 then 2 else 3 : Fin 4)
    let rows : Finset (Fin 6) := {0,1,2}
    (∀ y : Fin 4, let count := #{x : Fin 6 | ∃ s, E x s = y}; 0 < count ∧ count ≤ 2) ∧
      rows.card = 3 ∧ ((rows ×ˢ univ).filter (fun z ↦ E z.1 z.2 = 0)).card = 4 ∧
      flatOut E rows 0 = 2/3 ∧ collision (flatOut E rows) = 5/9 ∧
        2 / (4 : ℝ) < collision (flatOut E rows) := by
  intro E rows
  have H (y : Fin 4) : ((rows ×ˢ univ).filter (fun z ↦ E z.1 z.2 = y)).card =
      (if y = 0 then 4 else if y = 1 then 2 else 0) := by dsimp [rows,E]; decide +revert +kernel
  have hrows : rows.card = 3 := by dsimp [rows]; decide
  have cp : collision (flatOut E rows) = 5/9 := by
    simp only [collision, flatOut, H, hrows, Fin.sum_univ_four]; norm_num
  refine ⟨?_, hrows, ?_, ?_, cp, ?_⟩
  · dsimp [E]; decide +kernel
  · simpa using H 0
  · simp only [flatOut, H, hrows]; norm_num
  · rw [cp]; norm_num

/-- **No seed is needed when the only test source is uniform.** For the full row set, the
identity table sends it to the uniform law for any nonempty finite alphabet. The output count
can grow arbitrarily while the seed still has one value, so the square-root alternative alone
cannot be a universal lower bound.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 6.4(3), p. 205, uses a minimum of two lower-bound scales;
this diagnostic isolates the full-source-size boundary case. -/
theorem full_source {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] :
    collision (flatOut (fun (x : X) (_ : Unit) ↦ x) univ) = (Fintype.card X : ℝ)⁻¹ := by
  have f (y : X) : flatOut (fun (x : X) (_ : Unit) ↦ x) univ y = (Fintype.card X : ℝ)⁻¹ := by
    have he : ((univ : Finset X) ×ˢ (univ : Finset Unit)).filter (fun z ↦ z.1 = y) = {(y,())} := by
      ext ⟨x,u⟩; simp
    unfold flatOut
    rw [he]
    simp
  simp [collision, f, sq, Fintype.card_ne_zero]

end CollisionSeedObstructionTest
