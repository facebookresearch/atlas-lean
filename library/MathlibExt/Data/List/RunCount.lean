/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Defs

/-!
# The number of runs of a word

A *run* of a word is a maximal block of equal consecutive letters. `runCount l` is the number of
runs of `l`. The lemmas on it are in `MathlibExt.Combinatorics.Tree.XBWT`, whose name it keeps.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Tree.XBWT

variable {α : Type*} [DecidableEq α]

/-- **Number of runs of a word.** `runCount l` is the number of maximal blocks of equal
consecutive letters of `l`: `runCount [] = 0`, and `runCount (a :: l)` is `runCount l` when `l`
starts with `a` and `runCount l + 1` otherwise.

Source: T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets",
arXiv:1809.07320v5 (2021), Section 1 (a run is a maximal non-empty unary substring). -/
def runCount : List α → ℕ
  | [] => 0
  | a :: l => runCount l + if l.head? = some a then 0 else 1

end MathlibExt.Combinatorics.Tree.XBWT
