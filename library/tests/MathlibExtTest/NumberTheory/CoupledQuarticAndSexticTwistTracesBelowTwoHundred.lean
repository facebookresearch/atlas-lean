/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoupledQuarticAndSexticTwistTracesBelowTwoHundred
meta import MathlibExt.NumberTheory.CoupledQuarticAndSexticTwistTracesBelowTwoHundred

/--
info: 'MetaMathlibExt.joint_quartic_and_sextic_twist_traces_at_primes_below_two_hundred'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetaMathlibExt.joint_quartic_and_sextic_twist_traces_at_primes_below_two_hundred

open MetaMathlibExt.ZagierTwists

-- At p = 13 and u = 1: y² = x³ + x has trace -6 and y² = x³ + 1 has trace 2,
-- the first entry of the table.
#guard trace 0 1 false == -6 && trace 0 1 true == 2 && answer 0 0 == (-6, 2)
