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
# The finite check for six reflected pairs with a center, first part

One lemma for each choice of the first four parities that does not begin with two odd exponents.
They are evaluated in the kernel, apart from the other cases so that no single file takes long.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false
set_option maxRecDepth 16384

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

private theorem masks6CenterPrefix0000 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0001 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0010 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0011 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, false, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0100 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0101 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0110 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix0111 (p5 p6 : Bool) :
    checkMask 6 true ![false, false, true, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix1000 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, false, false, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

private theorem masks6CenterPrefix1001 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, false, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 199 possible collisions to check.
private theorem masks6CenterPrefix1010Leaf00 :
    checkMask 6 true ![false, true, false, true, false, false, false] = true := by decide +kernel

private theorem masks6CenterPrefix1010Leaf01 :
    checkMask 6 true ![false, true, false, true, false, false, true] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 207 possible collisions to check.
private theorem masks6CenterPrefix1010Leaf10 :
    checkMask 6 true ![false, true, false, true, false, true, false] = true := by decide +kernel

private theorem masks6CenterPrefix1010Leaf11 :
    checkMask 6 true ![false, true, false, true, false, true, true] = true := by decide +kernel

private theorem masks6CenterPrefix1010 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, true, false, p5, p6] = true := by
  cases p5 <;> cases p6
  · exact masks6CenterPrefix1010Leaf00
  · exact masks6CenterPrefix1010Leaf01
  · exact masks6CenterPrefix1010Leaf10
  · exact masks6CenterPrefix1010Leaf11

private theorem masks6CenterPrefix1011 (p5 p6 : Bool) :
    checkMask 6 true ![false, true, false, true, true, p5, p6] = true := by
  cases p5 <;> cases p6
  all_goals as_aux_lemma => decide +kernel

end MathlibExt.Algebra.PalindromicZeroOneWanted
