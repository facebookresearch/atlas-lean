/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.InfiniteWord.ThueMorseOverlapFree

open MetaMathlibExt

example (s : ℕ) : ∃ i ≤ 5, thueMorse (s + i) ≠ thueMorse (s + 5 + i) := by
  by_contra! H; exact thueMorse_overlap_free s 5 (by decide) H

#print axioms thueMorse_overlap_free
#print axioms thueMorse_cube_free
