/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Algebra.PalindromicZeroOneIrreducibleCompPowTwoPow.Checker
import Mathlib.Data.Fin.VecNotation

/-!
# The finite check for six reflected pairs with a center, second part

One lemma for each choice of the first four parities that begins with two odd exponents.
They are evaluated in the kernel, apart from the other cases so that no single file takes long.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false
set_option maxRecDepth 16384

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

set_option maxHeartbeats 400000 in
-- This single parity assignment has 251 possible collisions to check.
private theorem masks6CenterPrefix1100Leaf00 :
    checkMask 6 true ![false, true, true, false, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1100Leaf01 :
    checkMask 6 true ![false, true, true, false, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 219 possible collisions to check.
private theorem masks6CenterPrefix1100Leaf10 :
    checkMask 6 true ![false, true, true, false, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1100Leaf11 :
    checkMask 6 true ![false, true, true, false, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1100 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1100Leaf00
  · exact masks6CenterPrefix1100Leaf01
  · exact masks6CenterPrefix1100Leaf10
  · exact masks6CenterPrefix1100Leaf11

set_option maxHeartbeats 600000 in
-- This single parity assignment has 305 possible collisions to check.
private theorem masks6CenterPrefix1101Leaf00 :
    checkMask 6 true ![false, true, true, false, true, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1101Leaf01 :
    checkMask 6 true ![false, true, true, false, true, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 198 possible collisions to check.
private theorem masks6CenterPrefix1101Leaf10 :
    checkMask 6 true ![false, true, true, false, true, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1101Leaf11 :
    checkMask 6 true ![false, true, true, false, true, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1101 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1101Leaf00
  · exact masks6CenterPrefix1101Leaf01
  · exact masks6CenterPrefix1101Leaf10
  · exact masks6CenterPrefix1101Leaf11

set_option maxHeartbeats 600000 in
-- This single parity assignment has 356 possible collisions to check.
private theorem masks6CenterPrefix1110Leaf00 :
    checkMask 6 true ![false, true, true, true, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1110Leaf01 :
    checkMask 6 true ![false, true, true, true, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 198 possible collisions to check.
private theorem masks6CenterPrefix1110Leaf10 :
    checkMask 6 true ![false, true, true, true, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1110Leaf11 :
    checkMask 6 true ![false, true, true, true, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1110 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1110Leaf00
  · exact masks6CenterPrefix1110Leaf01
  · exact masks6CenterPrefix1110Leaf10
  · exact masks6CenterPrefix1110Leaf11

private theorem masks6CenterPrefix1111 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, true, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

end MathlibExt.Algebra.PalindromicZeroOneWanted
