/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DesignLookupReconstruction
import Mathlib.Tactic

/-! # A parity relation on three overlapping blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.4, pp. 234–235, supplies the generator and reconstruction argument.
The triangle of blocks, its parity test, and the exact table contents are examples chosen here.
-/

open DesignLookupReconstruction Finset
open scoped BigOperators

private def blocks : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]

private def node : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![1, 2], ![0, 2]]

private def order (i : Fin 3) : Fin 2 ≃ blocks i where
  toFun k := ⟨node i k, by revert i k; decide⟩
  invFun t := if t.val = node i 0 then 0 else 1
  left_inv := by revert i; decide
  right_inv := by revert i; decide

private def parity (y : Fin 2 → Bool) := xor (y 0) (y 1)

private def test (v : Fin 3 → Bool) := decide (v 2 = xor (v 0) (v 1))

-- The three parities from a single seed always pass. Only four of the eight uniform words do.
example : (∀ x, test (generate blocks order parity x) = true) ∧
    #{r | test r = true} = 4 := by decide

-- Fix the off-block bit (coordinate 1). Both predecessor tables are two bits long. Toggling
-- the fixed bit complements their addressed outputs at every target input.
example (j : Fin 2) (y : Fin 2 → Bool) :
    lookup blocks order 2 j.castSucc (table blocks order parity 2 j.castSucc (fun _ => true)) y =
    !lookup blocks order 2 j.castSucc (table blocks order parity 2 j.castSucc (fun _ => false)) y :=
  by simp only [lookup_spec]; revert j y; decide

-- Four stored bits, not eight bits for two full two-coordinate tables. Padding entries before
-- the pivot are immaterial; either fixed trial bit reconstructs parity at all four inputs.
example : ∀ (c b : Bool) (y : Fin 2 → Bool),
    predict blocks order 2 (fun j _ => table blocks order parity 2 j (fun _ => c)) test
      (fun _ => false) b y = parity y := by
  simp only [predict, lookup_spec]
  decide

-- A full set of hypotheses for the strict-gap theorem, at ε = 1/3 < 1/2.
example : ∃ (i : Fin 3) (z : {t // t ∉ blocks i} → Bool) (r : {j // j ≠ i} → Bool) (b : Bool),
    1 / 2 + (1 / 3 : ℝ) / 3 < 𝔼 y,
      if predict blocks order i (fun j _ => table blocks order parity i j z) test r b y = parity y
      then (1 : ℝ) else 0 := by
  apply reconstruct (by decide)
  have h₁ : ∀ x, test (generate blocks order parity x) = true := by decide
  have h₂ : #{r | test r = true} = 4 := by decide
  norm_num [h₁, Fintype.expect_const, expect, h₂, NNRat.smul_def]

-- A disjoint predecessor needs just the one constant entry; an overlap of size one needs two.
private def mixed : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]

example (v : (j : Fin 3) → j < 2 → Vector Bool (2 ^ (mixed j ∩ mixed 2).card)) :
    (v 0 (by decide)).toArray.size + (v 1 (by decide)).toArray.size = 3 := by
  simp only [Vector.size_toArray]
  decide
