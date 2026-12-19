/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TupleDistanceAmplification
import Mathlib.Data.Fin.VecNotation

/-!
# Diagnostics for tuple and parity distance

A pair at binary distance two out of three has negative signed agreement. Cubing that signed
agreement shows why natural subtraction cannot be used for the parity formula. Even parity
erases the distinction between a word and its complement.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace TupleDistanceAmplificationTest

open Cslib.CodingTheory Cslib.CodingTheory.TupleDistanceAmplification LinearCode Module

private abbrev F := ZMod 2

/-- **Full tuples and odd parity give different distances.**
For binary words $000$ and $110$ sampled on all $27$ ordered triples, the full tuple symbols
differ at $26$ positions, while their parities differ at $14$ positions.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.18(4)–(5), p. 48 (diagnostic chosen here). -/
theorem triple_distances :
    hammingDist (tuple 3 (![0, 0, 0] : Fin 3 → ZMod 2)) (tuple 3 ![1, 1, 0]) = 26 ∧
    hammingDist (parity 3 3 ![0, 0, 0]) (parity 3 3 ![1, 1, 0]) = 14 := by decide +kernel

-- At even arity two distinct, complementary words collide.
example : (![0, 1, 0] : Fin 3 → F) ≠ ![1, 0, 1] ∧
    parity 3 2 ![0, 1, 0] = parity 3 2 ![1, 0, 1] := by decide +kernel

-- An alphabet with three letters keeps the complete ordered pair as its new symbol.
example : hammingDist (tuple 2 (![0, 1, 2] : Fin 3 → Fin 3)) (tuple 2 ![0, 2, 1]) = 8 := by
  decide +kernel

private abbrev C : LinearCode F (Fin 2) := ⊤
private lemma min_original : C.minDist = 1 := by
  apply le_antisymm _ (one_le_minDist C)
  let a : Fin 2 → F := ![0, 0]
  let b : Fin 2 → F := ![1, 0]
  have hm := minDist_le (C := C) (show a ∈ C from Submodule.mem_top)
    (show b ∈ C from Submodule.mem_top) (by decide : a ≠ b)
  simpa only [show hammingDist a b = 1 by decide, Nat.cast_one] using hm

-- The image of the full binary two-dimensional code has length eight, rank two and distance four.
example : let C' : LinearCode F (Fin 3 → Fin 2) := C.map (parity 2 3)
    finrank F C' = 2 ∧ C'.minDist = 4 := by
  intro C'
  obtain ⟨_, hdim, hmin⟩ := parity_parameters (by decide : Odd 3) C
  obtain ⟨D, he, hf⟩ := hmin 1 (by simpa using min_original)
  norm_num at hf
  have hd : D = 4 := by omega
  exact ⟨hdim.trans (by simp [C]), he.trans (by rw [hd]; rfl)⟩

end TupleDistanceAmplificationTest
