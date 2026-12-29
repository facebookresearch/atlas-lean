/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP

/-!
# Tests for the temporal constraint verifier

The two listed variables have values `-1/2` and `1/3`, hence directed difference `5/6`.
The other variables need no rows.
-/

namespace CSLibExtTest.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

private def point (e : Endpoint) := (e, e)

private def network : TemporalConstraintSatisfactionInstance :=
  (2 ^ 80, [(0, [point (0, 0, 1), point (0, 1, 2)]), (37, [point (1, 0, 3)])],
    [(0, 37, [point (5, 0, 6)])])

private def witness : Cert := (6, 3, [(0, 0), (37, 5)])

example : verify (bitEncode network, bitEncode witness) = true := by
  simp only [verify, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [check, WellFormed, covered, network, witness, point, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, interval_iff]
  decide

-- Reversing the binary constraint changes the answer for this witness.
example : ¬check (network.1, network.2.1, [(37, 0, [point (5, 0, 6)])]) witness := by
  simp only [check, WellFormed, covered, network, witness, point, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, interval_iff]
  decide

-- One variable cannot take different values in different constraints.
example : ¬check network (6, 3, (0, 3) :: witness.2.2) := by
  intro h
  exact absurd (h.2.2.1 (0, 3) (by decide) (0, 0) (by decide) rfl) (by decide)

-- Even an unused disjunct must have positive denominators.
example : ¬check (1, [(0, [point (0, 1, 2), point (0, 0, 0)])], []) witness := by
  intro h
  exact absurd ((h.1.1 _ List.mem_cons_self).2 _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    (by decide)

example : check (0, [], []) (1, 0, []) := by decide
example : ¬check (1, [(0, [])], []) witness := by decide
example : verify ([], bitEncode witness) = false := by decide
example : verify (bitEncode network, []) = false := by
  simp only [verify, bitDecode_bitEncode]
  rfl

end CSLibExtTest.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP
