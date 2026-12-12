/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineMajorityListChoice
import Mathlib.Tactic

/-! # Third-list design for majority hits of affine addresses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, p. 65. Vadhan gives pairwise independence of affine addresses. The majority-hit list optimization and all tied optima are proved here. -/

namespace AffineMajorityListChoiceTest
open MathlibExt.Combinatorics.AffineMajorityListChoice
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

example : count (2 : ZMod 3) {0} {0} {0}=1 ∧ count (2 : ZMod 3) {0} {0} {1}=3 := by
  unfold count
  have all : (Finset.univ : Finset (ZMod 3))={0,1,2} := by decide
  have h0 : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  simp only [all,Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_singleton,
    Finset.mem_singleton]
  simp only [div_eq_zero_iff,show (2 : ZMod 3) ≠ 0 by decide,or_false]
  decide
end AffineMajorityListChoiceTest
