/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.MatchingAssistedCut
import Mathlib.Tactic

/-! # Matching bonus on a triangle and sharp loss on weighted comparisons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §3.4.2, pp. 60–61, analyzes the unweighted vertex rule. These paired
and weighted examples test the extension here, not examples from the book.
-/

open MatchingAssistedCut Finset

-- Block zero is a matched pair; the false slot of block one is the third vertex. There are
-- three different unordered edges, with an unused (isolated) fourth slot.
private def triangle (a b c : ℚ) : Fin 3 → Edge 2 :=
  ![⟨(0, false), (0, true), by decide, by decide, a⟩,
    ⟨(0, false), (1, false), by decide, by decide, b⟩,
    ⟨(0, true), (1, false), by decide, by decide, c⟩]

private def score (E : Fin 3 → Edge 2) (r : Fin 2 → Bool) : ℚ :=
  ∑ e, if color r (E e).u = color r (E e).v then 0 else (E e).weight

-- Every orientation of the pair and singleton attains exactly (3+1)/2 = 2.
example : ∀ r : Fin 2 → Bool, score (triangle 1 1 1) r = 2 := by decide +kernel

-- A larger oracle loss than one might expect from merely counting earlier vertices:
-- in this weighted triangle the right choice cuts 17 / 2, the wrong choice 9 / 2, the initial
-- conditional expectation is 13 / 2. A local score deficit of four loses exactly two from it.
example : let E := triangle 4 (9 / 2) (1 / 2)
    let r := orient (greedy E) 2 le_rfl
    r 0 = false ∧ r 1 = true ∧ score E r = 17 / 2 ∧
      fair E 2 le_rfl (fun _ => true) = 13 / 2 ∧ score E (fun _ => false) = 9 / 2 :=
  by decide +kernel

-- Reversing both block orientations complements all vertex colors without changing the cut.
example : ∀ r : Fin 2 → Bool,
    score (triangle 4 (9 / 2) (1 / 2)) r = score (triangle 4 (9 / 2) (1 / 2)) (fun i => !r i) :=
  by decide +kernel
