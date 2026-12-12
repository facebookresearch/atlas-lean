/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.SmallOrderFoldedWords
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Polynomial Cslib.CodingTheory Cslib.CodingTheory.FoldedReedSolomon

namespace CSLibExtTest.Coding.SmallOrderFoldedWords

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev K := ZMod 7

/-- **Order two retains three free coefficients through degree five.** Over the field with
seven elements the equation $f(-X)=f(X)$ has exactly $343$ solutions of degree at most five,
including zero. The odd degree bound does not create a fourth coefficient.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §17.5, Exercise 17.3(1), p. 366 (specialisation of the exact count
proved here). -/
public theorem count_even_quintics :
    Nat.card {f : (ZMod 7)[X] // f.natDegree ≤ 5 ∧ f.comp (-X) = f} = 343 := by
  have h := card_fixed_polynomials (IsPrimitiveRoot.neg_one (R := K) 7 (by decide)) (by decide) 5
  simpa only [map_neg, C_1, neg_mul, one_mul, ZMod.card,
    show (7 : ℕ) ^ (5 / 2 + 1) = 343 by decide] using h

private def a : Fin 3 → Kˣ := ![1, Units.mk0 2 (by decide), Units.mk0 3 (by decide)]

private lemma roots : IsPrimitiveRoot (-1 : Kˣ) 2 :=
  IsPrimitiveRoot.coe_units_iff.mp (IsPrimitiveRoot.neg_one 7 (by decide))

-- The cosets are {1,6}, {2,5}, {3,4}; their square nodes are 1,4,2. At these nodes
-- g=X+1 gives the scalar word (2,5,3), folded as ((2,2),(5,5),(3,3)) using f=X²+1.
example : (foldedEncode (s := 2) (-1 : Kˣ) a (X ^ 2 + 1)) =
    fun i (_ : Fin 2) ↦ (![2, 5, 3] : Fin 3 → K) i := by
  funext i j
  rw [foldedEncode_apply, eval_add, eval_pow, eval_X, eval_one]
  revert i j
  decide +kernel

example : (Module.finrank K (ReedSolomon.code (fun i ↦ (a i : K) ^ 2) 2) : ℚ) / 3 = 2 / 3 ∧
    (Module.finrank K (foldedLinearCode (-1) a 2 4) : ℚ) / 6 = 2 / 3 := by
  have hi : ∀ i j, (a i : K) ^ 2 = (a j : K) ^ 2 → i = j := by decide +kernel
  have hg : ∀ x y : Fin 3 × Fin 2, (-1 : Kˣ) ^ x.2.val * a x.1 = (-1) ^ y.2.val * a y.1 →
      x = y := by decide +kernel
  simpa using coset_rates (-1 : Kˣ) a (by decide : 0 < 2) (fun _ _ ↦ hi _ _)
    (fun _ _ ↦ hg _ _) (by decide : 2 ≤ 3)

-- Changing one scalar symbol changes two scalar evaluations but only one folded block.
example : hammingDist (fun i (_ : Fin 2) ↦ (![2, 5, 3] : Fin 3 → K) i)
    (fun i _ ↦ (![2, 0, 3] : Fin 3 → K) i) = 1 := by
  rw [(constantBlock_subcode (-1 : Kˣ) roots (by decide) a 2).1]
  decide

end CSLibExtTest.Coding.SmallOrderFoldedWords
