/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DistributedSatisficingMemNP

/-!
# ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN belongs to NP: tests

The theorem in the form stated for the problem; the check of certificates on small instances,
including the cases where an agent has no observation; and a well-formed no-instance rejected by
the decision problem and by the check with every certificate.
-/

namespace CSLibExtTest.Complexity.NPComplete.DistributedSatisficingMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

-- The theorem, in the form stated for the problem.
example : distributedSatisficingDec ∈ Cslib.Complexity.NP :=
  distributedSatisficing_mem_NP

-- Two observations and two decisions for each agent; the decisions must agree with agent I's
-- observation.
private abbrev agree : DistributedSatisficingInstance :=
  (2, 2, 2, 2, [(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 1), (1, 1, 1, 1)])

-- Agent I copies its observation; agent II cannot know it, so no rule works for agent II.
example : check (agree, [0, 1], [0, 0]) = false := by decide

-- Agent II's decision on its observation `0` would have to be `0` (with agent I's observation
-- `0`) and `1` (with agent I's observation `1`).
private theorem agree_infeasible : ¬ DistributedSatisficingFeasible agree :=
  fun ⟨gI, gII, hg⟩ => by
    have e := And.intro (hg 0 0) (hg 1 0)
    simp [agree] at e
    omega

-- So the decision problem rejects the encoding of `agree` ...
example : distributedSatisficingDec (bitEncode agree) = false := by
  simp [distributedSatisficingDec, bitDecode_bitEncode, agree_infeasible]

-- ... and the check rejects it with every certificate.
example (w : Certificate) : check (agree, w) = false :=
  Bool.eq_false_iff.2 fun h => agree_infeasible (check_sound h).2

-- If agent II's decision may be anything, agent I's copy works.
private abbrev free : DistributedSatisficingInstance :=
  (2, 2, 2, 2, [(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)])

example : check (free, [0, 1], [0, 0]) = true := by decide

-- The decisions of agent I listed in the wrong order.
example : check (free, [1, 0], [0, 0]) = false := by decide

-- A decision missing, and one too many.
example : check (free, [0], [0, 0]) = false := by decide
example : check (free, [0, 1, 0], [0, 0]) = false := by decide

-- A decision out of range.
example : check (free, [0, 2], [0, 0]) = false := by decide

-- An instance that lists an observation out of range is not well formed.
example : check ((1, 1, 1, 1, [(0, 0, 0, 0), (1, 0, 0, 0)]), [0], [0]) = false := by decide

-- With no observation for agent II, agent I needs a decision: none here.
example : check ((2, 0, 0, 1, []), [], []) = false := by decide

-- With no observation for agent I, the condition is vacuous, even for many observations of
-- agent II, given one decision.
example : check ((0, 1000, 0, 1, []), [], []) = true := by decide

-- A well-formed instance with decision rules has a passing certificate.
example : ∃ w : Certificate, check (free, w) = true :=
  have hw : WellFormed free := by simp [WellFormed]
  have hf : DistributedSatisficingFeasible free :=
    (check_sound (w := ([0, 1], [0, 0])) (by decide)).2
  (check_complete hw hf).imp fun _ h => h.1

end CSLibExtTest.Complexity.NPComplete.DistributedSatisficingMemNP
