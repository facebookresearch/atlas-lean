/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile

/-!
# Tests for the profiles of weak ascent sequences

The profile system reproduces known numbers of weak ascent sequences: `106` of length five without
any restriction, and the Catalan number `42` of length five without a descent. The states after a
few letters are computed for concrete patterns.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderProfile

open MetaMathlibExt WeakAscentProfile
open AscentProfile (flagsOf)

/-! ### Numbers of avoiding sequences -/

example : (weakAscentAvoiders ∅ 5).ncard = 106 := by
  rw [ncard_weakAscentAvoiders (Finset.empty_subset _)]
  decide +kernel

example : (weakAscentAvoiders {[0, 1, 0], [0, 2, 1], [1, 0, 0], [1, 0, 1]} 5).ncard = 42 := by
  rw [ncard_weakAscentAvoiders (by decide)]
  decide +kernel

example : (weakAscentAvoiders lengthThreePatterns 3).ncard = 0 ∧
    (weakAscentAvoiders lengthThreePatterns 2).ncard = 2 ∧
      (weakAscentAvoiders lengthThreePatterns 0).ncard = 1 := by
  rw [ncard_weakAscentAvoiders subset_rfl, ncard_weakAscentAvoiders subset_rfl,
    ncard_weakAscentAvoiders_zero subset_rfl]
  decide +kernel

/-! ### States -/

example : flagsOf {[0, 0, 0], [0, 2, 1], [1, 1, 0]} = forbid [0, 21, 110] := by decide

-- After `0`, the letters `0` and `1` can follow. Both are weak ascents and allow the value `2`,
-- which `001` and `012` make unusable after `0` and after `1`, respectively.
example : kids (forbid []) true [] start.2 =
    [(true, [.site true true, .site false true, .site false true]),
      (true, [.site true false, .site true true, .site false true])] := by
  decide

example : kids (forbid [1]) true [] start.2 =
    [(false, [.site true true]),
      (true, [.site true false, .site true true, .site false true])] := by
  decide

example : kids (forbid [12]) true [] start.2 =
    [(true, [.site true true, .site false true, .site false true]),
      (false, [.site true false, .site true true])] := by
  decide

-- If `010` is forbidden, then the letter `0` stays in the profile of `01` as a dead symbol.
example : upd (forbid [10]) true [.site true true] false true [] =
    (true, [.dead, .site true true, .site false true]) := by
  decide

-- After a strict descent, no larger value becomes possible.
example : upd (forbid []) true [] true false [.site true true, .site false true] =
    (true, [.site true true, .site true true, .site false true]) := by
  decide

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderProfile
