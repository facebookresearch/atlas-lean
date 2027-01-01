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
# The finite check for six reflected pairs without a center

One lemma for each choice of the first three parities. They are evaluated in the kernel, apart from
the other cases so that no single file takes long.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false
set_option maxRecDepth 16384

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

private theorem masks6PairsPrefix000 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, false, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix001 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, false, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix010 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, true, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix011 (p4 p5 : Bool) :
    checkMask 6 false ![false, false, true, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix100 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, false, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix101 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, false, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  all_goals as_aux_lemma => decide +kernel

private theorem masks6PairsPrefix110Leaf00 :
    checkMask 6 false ![false, true, true, false, false, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix110Leaf01 :
    checkMask 6 false ![false, true, true, false, false, true, false] = true := by decide +kernel

set_option maxHeartbeats 400000 in
-- This single parity assignment has 195 possible collisions to check.
private theorem masks6PairsPrefix110Leaf10 :
    checkMask 6 false ![false, true, true, false, true, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix110Leaf11 :
    checkMask 6 false ![false, true, true, false, true, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix110 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, true, false, p4, p5, false] = true := by
  cases p4 <;> cases p5
  · exact masks6PairsPrefix110Leaf00
  · exact masks6PairsPrefix110Leaf01
  · exact masks6PairsPrefix110Leaf10
  · exact masks6PairsPrefix110Leaf11

set_option maxHeartbeats 400000 in
-- This single parity assignment has 215 possible collisions to check.
private theorem masks6PairsPrefix111Leaf00 :
    checkMask 6 false ![false, true, true, true, false, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf01 :
    checkMask 6 false ![false, true, true, true, false, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf10 :
    checkMask 6 false ![false, true, true, true, true, false, false] = true := by decide +kernel

private theorem masks6PairsPrefix111Leaf11 :
    checkMask 6 false ![false, true, true, true, true, true, false] = true := by decide +kernel

private theorem masks6PairsPrefix111 (p4 p5 : Bool) :
    checkMask 6 false ![false, true, true, true, p4, p5, false] = true := by
  cases p4 <;> cases p5
  · exact masks6PairsPrefix111Leaf00
  · exact masks6PairsPrefix111Leaf01
  · exact masks6PairsPrefix111Leaf10
  · exact masks6PairsPrefix111Leaf11

end MathlibExt.Algebra.PalindromicZeroOneWanted
