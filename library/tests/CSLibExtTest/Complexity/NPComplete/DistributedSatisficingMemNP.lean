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
including the cases where an agent has no observation; a well-formed no-instance rejected by the
decision problem and by the verifier with every certificate; and the verifier on encoded
instances and certificates, through `verify_of_decode`.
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
example : check agree ([0, 1], [0, 1], [0, 1], [0, 0]) = false := by decide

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

-- ... and the verifier rejects it with every bit string as certificate.
example (w : List Bool) : verify (bitEncode agree, w) = false := by
  cases hw : bitDecode (α := Certificate) w with
  | none => exact verify_of_decode_none_right hw _
  | some c =>
    rw [verify_of_decode (bitDecode_bitEncode _) hw]
    cases hc : check agree c with
    | false => rfl
    | true => exact absurd (check_sound hc).2 agree_infeasible

-- If agent II's decision may be anything, agent I's copy works.
private abbrev free : DistributedSatisficingInstance :=
  (2, 2, 2, 2, [(0, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 0)])

example : check free ([0, 1], [0, 1], [0, 1], [0, 0]) = true := by decide

-- The observations listed in another order, with their decisions.
example : check free ([1, 0], [1, 0], [1, 0], [0, 0]) = true := by decide

-- An observation listed twice, and one missing.
example : check free ([0, 0], [0, 0], [0, 1], [0, 0]) = false := by decide

-- A decision out of range.
example : check free ([0, 1], [0, 2], [0, 1], [0, 0]) = false := by decide

-- With no observation for agent II, agent I needs a decision: none here.
example : check (2, 0, 0, 1, []) ([], [], [], []) = false := by decide

-- With no observation for agent I, the condition is vacuous, even for many observations of
-- agent II, given one decision.
example : check (0, 1000, 0, 1, []) ([], [], [], []) = true := by decide

-- The verifier on encodings computes the check.
example : verify (bitEncode free, bitEncode (([0, 1], [0, 1], [0, 1], [0, 0]) : Certificate)) =
    true := by
  rw [verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : verify (bitEncode agree, bitEncode (([0, 1], [0, 1], [0, 1], [0, 0]) : Certificate)) =
    false := by
  rw [verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

end CSLibExtTest.Complexity.NPComplete.DistributedSatisficingMemNP
