/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Coding.PerfectCodeBlockError
import Mathlib.Tactic

/-! # Miscorrection, nonzero crossover and a translated code

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS supplies the packing and noise models. The mask, crossover and translated-code examples are
checked here. -/

namespace Cslib.CodingTheory.PerfectCodeBlockErrorTest

open PerfectCodeBlockError Finset

-- Starting at 0000000, flips in positions 1 and 2 give syndrome 3. The actual decoder flips
-- position 3 as well, returning 1110000 (a different valid codeword), not the transmitted word.
example : Hamming74.decode ![1, 1, 0, 0, 0, 0, 0] = Hamming74.encode ![1, 0, 0, 0] ∧
    Hamming74.encode ![1, 0, 0, 0] ≠ 0 := by decide +kernel

-- All sixteen messages have exactly the same word-error probability at crossover 1/4.
example (m : Fin 4 → ZMod 2) : blockError Hamming74.decode (Hamming74.encode m)
    ⟨1 / 4, by constructor <;> norm_num⟩ = 4547 / 8192 := by
  rw [(hamming74_block_error m).1]; norm_num

-- A translate of the three-bit repetition code: perfect although it does not contain zero.
private def C : Finset (Fin 3 → ZMod 2) := {![0, 0, 1], ![1, 1, 0]}
private theorem perfect : PerfectOne C := by unfold PerfectOne ExistsUnique; decide +kernel
example : (0 : Fin 3 → ZMod 2) ∉ C ∧ decode C perfect ![1, 0, 0] = ![1, 1, 0] := by
  refine ⟨by decide, ?_⟩
  exact (choose_eq_iff ..).2 ⟨by decide, by decide⟩

end Cslib.CodingTheory.PerfectCodeBlockErrorTest
