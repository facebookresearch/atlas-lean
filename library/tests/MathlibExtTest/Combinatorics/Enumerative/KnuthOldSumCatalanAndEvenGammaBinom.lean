/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KnuthOldSumCatalanAndEvenGammaBinom

open MetaMathlibExt

/--
info: 'MetaMathlibExt.gammaBinom_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gammaBinom_zero_right

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_two_pow_catalan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_neg_one_pow_choose_two_pow_catalan

/--
info: 'MetaMathlibExt.sum_choose_two_mul_gammaBinom_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_choose_two_mul_gammaBinom_even
