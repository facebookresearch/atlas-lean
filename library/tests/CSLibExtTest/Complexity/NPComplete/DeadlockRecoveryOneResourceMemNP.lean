/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DeadlockRecoveryOneResourceMemNP

/-!
# Single-resource recovery verifier tests

Aborting the first process frees just one unit. The second process can then finish and
release the extra unit the last process needs. The same verifier must reject an undecodable
input and a decoded instance without a resource, even with no processes to run.
-/

namespace CSLibExtTest.Complexity.NPComplete.DeadlockRecoveryOneResourceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DeadlockRecoveryOneResource
open MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery
  (DeadlockRecoveryInstance DeadlockRecoveryFeasible)

private abbrev sequential : DeadlockRecoveryInstance :=
  ([3], [(1, [1], [1]), (2, [1], [1]), (2, [1], [2])], 1)

private def noResource : DeadlockRecoveryInstance := ([], [], 0)

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sequential).length ∧
      V (bitEncode sequential, w) = true) ∧
    ∀ x ∈ [[], bitEncode noResource], ¬∃ w : List Bool, w.length ≤ p.eval x.length ∧
      V (x, w) = true := by
  obtain ⟨p, V, hV, h⟩ := deadlockRecoveryOneResource_mem_NP
  refine ⟨p, V, hV, (h _).mp ?_, fun x hx hw => ?_⟩
  · have hs : WellFormed sequential :=
      ⟨by unfold MetaMathlibExt.Complexity.NPComplete.DeadlockRecovery.WellFormed; decide, rfl⟩
    have hf : DeadlockRecoveryFeasible sequential :=
      ⟨{0}, by decide, [1, 2], by decide, by decide, by decide⟩
    simp [deadlockRecoveryOneResourceDec, hs, hf]
  · have ha := (h x).mpr hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hd : bitDecode (α := DeadlockRecoveryInstance) [] = none := rfl
      simp [deadlockRecoveryOneResourceDec, hd] at ha
    · have hn : ¬ WellFormed noResource := fun hw => Nat.zero_ne_one hw.2
      simp [deadlockRecoveryOneResourceDec, hn] at ha

end CSLibExtTest.Complexity.NPComplete.DeadlockRecoveryOneResourceMemNP
