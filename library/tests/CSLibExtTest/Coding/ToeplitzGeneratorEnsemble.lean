/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ToeplitzGeneratorEnsemble
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory Cslib.CodingTheory.ToeplitzEnsemble Matrix Finset Module
open scoped Matrix

namespace CSLibExtTest.Coding.ToeplitzGeneratorEnsemble

private abbrev K := ZMod 2

-- Four independent seed bits give the overlapping rows (b,c,d) and (a,b,c).
-- The sum of the rows hits each of the eight outputs twice, despite the overlap.
example : ∀ y : Fin 3 → K,
    (univ.filter fun a : Fin 4 → K ↦ (![1, 1] : Fin 2 → K) ᵥ* generator a = y).card = 2 := by
  decide +kernel

/-- **Exact binary screening count.** For binary Toeplitz generators of size two by four,
exactly eighteen of the thirty-two diagonal seeds send some nonzero message to weight below
two. The other fourteen generate a two-dimensional code of minimum distance at least two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§4.5, Exercise 4.6(2)–(3), pp. 88–89; uniformity for one message and a high-probability GV
consequence are requested; the binary 2×4 enumeration here finds 18 of 32 seeds fail the
weight-two target, leaving 14 passing seeds, each generating a dimension-two code. -/
public theorem binary_bad_seed_count :
    (univ.filter fun a : Fin 5 → ZMod 2 ↦ ∃ m : Fin 2 → ZMod 2, m ≠ 0 ∧
      hammingNorm (m ᵥ* (generator a : Matrix (Fin 2) (Fin 4) (ZMod 2))) < 2).card = 18 ∧
      Fintype.card (Fin 5 → ZMod 2) = 32 := by decide +kernel

-- Here the ball volume is five, and (2²−1)*5 = 15 is strictly smaller than 2⁴.
example : ∃ a : Fin 5 → K,
    let C := LinearCode.ofGenerator (generator a : Matrix (Fin 2) (Fin 4) K)
    finrank K C = 2 ∧ (2 : ℕ∞) ≤ C.minDist := by
  apply (toeplitz_gv (F := K) 2 4 2 (by decide) (by decide)).2
  rw [ZMod.card]; decide

end CSLibExtTest.Coding.ToeplitzGeneratorEnsemble
