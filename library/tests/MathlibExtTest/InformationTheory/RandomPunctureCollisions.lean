/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomPunctureCollisions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Same distances, different puncturing risks

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133 and Proposition 5.5(1), p. 134; the two four-bit codes and their enumerated collision statistics are local diagnostics of the puncturing results.
-/

open Finset InformationTheory.Puncture
private abbrev Code := Fin 4 → Fin 4 → Bool
private def fromBits (v : Fin 4 → ℕ) : Code := fun i j ↦ (v i).testBit j
private def C : Code := fromBits ![0, 1, 5, 11]
private def D : Code := fromBits ![0, 1, 6, 7]
private def K := (univ : Finset (Fin 4)).powersetCard 2
private def distFreq (E : Code) (h : ℕ) :=
  (univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ (support E p).card = h).card

-- Both pair-distance multisets are [1,1,2,2,3,3]. Among six two-coordinate masks, the
-- first code's collision counts are [1,1,1,1,1,3]; the second's are [0,0,2,2,2,2].
example : (fun i : Fin 5 ↦ distFreq C i) = ![0, 2, 2, 2, 0] ∧
    (fun i : Fin 5 ↦ distFreq D i) = ![0, 2, 2, 2, 0] := by decide
private def raw (E : Code) (r : ℕ) := ∑ T ∈ K, violations E T 1 ^ r
example : K.card = 6 ∧ raw C 1 = 8 ∧ raw D 1 = 8 ∧ raw C 2 = 14 ∧ raw D 2 = 16 := by decide
example : (K.filter fun T ↦ Function.Injective (restrict C T)).card = 0 ∧
    (K.filter fun T ↦ Function.Injective (restrict D T)).card = 2 := by decide

-- No retained coordinates collapse all six pairs, whereas retaining every coordinate
-- removes every collision in the first code. Threshold zero never counts a pair.
example : violations C ∅ 1 = 6 ∧ violations C univ 1 = 0 ∧ violations C ∅ 0 = 0 := by decide
-- With j>s the exact-distance event is empty even though the truncated second choice is one.
example : ((K.filter fun T ↦ (T ∩ (univ : Finset (Fin 4))).card = 3).card) = 0 := by decide
