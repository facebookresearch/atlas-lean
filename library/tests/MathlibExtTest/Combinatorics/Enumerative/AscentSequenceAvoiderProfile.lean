/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfile

/-!
# Tests for the profiles of ascent sequences

The profile system reproduces known numbers of ascent sequences: `53` of length five without any
restriction, `42` of length five that avoid `101`, and `16` of length five that avoid `001`. The
states after a few letters are computed for concrete patterns, and dead symbols are merged only
when they are neighbours.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfile

open MetaMathlibExt AscentProfile

/-! ### Numbers of avoiding sequences -/

example : (ascentAvoiders ∅ 5).ncard = 53 := by
  rw [ncard_ascentAvoiders (Finset.empty_subset _)]
  decide +kernel

example : (ascentAvoiders {[1, 0, 1]} 5).ncard = 42 := by
  rw [ncard_ascentAvoiders (by decide)]
  decide +kernel

example : (ascentAvoiders {[0, 0, 1]} 5).ncard = 16 := by
  rw [ncard_ascentAvoiders (by decide)]
  decide +kernel

example : (ascentAvoiders lengthThreePatterns 3).ncard = 0 ∧
    (ascentAvoiders lengthThreePatterns 2).ncard = 2 := by
  rw [ncard_ascentAvoiders subset_rfl, ncard_ascentAvoiders subset_rfl]
  decide +kernel

/-! ### States -/

-- After `0`, the letters `0` and `1` can follow; `012` makes the value `2` unusable after `01`.
example : kids (flagsOf {[0, 1, 2]}) true [] start.2 =
    [(true, [.site true false, .site false true]),
      (false, [.site true false, .site true false])] := by
  decide

-- Without `012`, the value `2` can follow `01`.
example : kids (flagsOf {[0, 2, 1]}) true [] start.2 =
    [(true, [.site true false, .site false true]),
      (true, [.site true false, .site true false, .site false true])] := by
  decide

-- If `010` is forbidden, then the letter `0` stays in the profile of `01` as a dead symbol.
example : (upd (flagsOf {[0, 1, 0]}) true [.site true false] false true []).2 =
    [.dead, .site true false, .site false true] := by
  decide

/-! ### Merging dead symbols -/

example : squash false [.dead, .dead, .site true false, .dead, .site false true, .dead, .dead] =
    [.dead, .site true false, .dead, .site false true, .dead] := by
  decide

example (n : ℕ) : paths (flagsOf {[0, 2, 1]}) n (true, [.dead, .dead, .site false true]) =
    paths (flagsOf {[0, 2, 1]}) n (true, [.dead, .site false true]) :=
  (paths_squash _ n true [.dead, .dead, .site false true]).symm

-- A dead symbol below the usable values can matter, here for `021`.
example : paths (flagsOf {[0, 2, 1]}) 2 (true, [.dead, .site true false, .site false true]) ≠
    paths (flagsOf {[0, 2, 1]}) 2 (true, [.site true false, .site false true]) := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.AscentSequenceAvoiderProfile
