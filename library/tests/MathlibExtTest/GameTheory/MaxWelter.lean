/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MaxWelter
import Mathlib.Tactic

/-!
**Two different low options from a gapped board.**
From the three occupied natural sites $1,4,8$, the final coin can jump across site four or
land just to its right. These two moves yield nimbers zero and one respectively. Further
checks separate the one-hole exception from the adjacent case and the packed terminal board.

Source: N. B. Ho, [*The game Max-Welter*](https://arxiv.org/pdf/1202.4075v6),
arXiv:1202.4075v6 (12 November 2013), §§2–3, Theorems 1–2; the move and boundary tests are
verified here.
-/

namespace MathlibExtTest.GameTheory.MaxWelter

open Finset MathlibExt.GameTheory.MaxWelter MetaMathlibExt.SpragueGrundy

private abbrev hasValue (s : Finset ℕ) (n : ℕ) :=
  MetaMathlibExt.SpragueGrundy.Equiv (game s) (nimHeap n)

example : {1, 3, 4} ∈ (game {1, 4, 8}).moves {1, 4, 8} ∧ hasValue {1, 3, 4} 0 :=
  ⟨by decide, (nimber_zero_iff _ (by decide)).mpr (by decide)⟩

example : {1, 4, 5} ∈ (game {1, 4, 8}).moves {1, 4, 8} ∧ hasValue {1, 4, 5} 1 :=
  ⟨by decide, (nimber_one_iff _ (by decide)).mpr (Or.inr (by decide))⟩

-- A lower coin cannot be moved while the rightmost coin stays put.
example : {1, 2, 8} ∉ (game {1, 4, 8}).moves {1, 4, 8} := by decide

-- Missing the penultimate square is the nonadjacent branch of the one-hole family.
example : hasValue {0, 1, 2, 4} 1 :=
  (nimber_one_iff _ (by decide)).mpr (Or.inl ⟨3, by decide, by decide, by decide⟩)

example : (game {0, 1}).moves {0, 1} = ∅ ∧ hasValue {0, 1} 0 :=
  ⟨by decide, (nimber_zero_iff _ (by decide)).mpr (by decide)⟩

end MathlibExtTest.GameTheory.MaxWelter
