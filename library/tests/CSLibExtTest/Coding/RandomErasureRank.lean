/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.RandomErasureRank
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Cslib.CodingTheory.ErasureRank Matrix Finset
open scoped Matrix

namespace CSLibExtTest.Coding.RandomErasureRank

private abbrev K := ZMod 2

/-- **Two visible binary columns.** For a uniform binary two-by-three generator, erase the
middle coordinate and transmit $(1,0)$. Exactly 40 of the 64 matrices yield ambiguous messages.
The observed failure probability $5/8$ is strictly smaller than the union bound $3/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §6.5, Exercise 6.7(2), pp. 129–130, asks for an averaged
codeword-failure bound. The binary example counting 40 of 64 generators with ambiguous messages
at a particular mask is supplied here. -/
public theorem two_visible_columns :
    let S : Finset (Fin 3) := {0, 2}
    let m : Fin 2 → ZMod 2 := ![1, 0]
    let all := (univ : Finset (Matrix (Fin 2) (Fin 3) (ZMod 2)))
    (all.filter fun G ↦ decode G S (observed G S m) = none).card = 40 ∧ all.card = 64 := by
  decide +kernel

-- In the zero generator all messages encode to the *same* full word. Hence message decoding
-- fails even though there is no ambiguity between distinct codewords.
example : let G : Matrix (Fin 2) (Fin 3) K := 0
    let S : Finset (Fin 3) := {0, 2}
    decode G S (observed G S 0) = none ∧ ∀ m : Fin 2 → K, m ᵥ* G = 0 := by
  refine ⟨by decide +kernel, fun m ↦ vecMul_zero m⟩

-- Six binary two-by-two matrices are invertible; the remaining ten have deficient rank.
example : Nat.card {G : Matrix (Fin 2) (Fin 2) K // G.rank = 2} = 6 := by
  rw [card_full_row_rank K (by decide), ZMod.card, Fin.prod_univ_two]
  decide

end CSLibExtTest.Coding.RandomErasureRank
