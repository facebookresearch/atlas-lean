/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Online.EligibleMachines

/-!
# Tests for jobs that may run only on some machines

* On 2 machines, the rule that prefers machine $0$ puts both jobs of $\{0, 1\}$ and then
  $\{0\}$ on machine $0$, while machine $1$ could take the first.
* On 8 machines, a valid deterministic rule, here one that takes some eligible machine, can be
  forced to put 4 of 8 jobs on one machine, while the 8 jobs fit one per machine.

Every hypothesis of the statements is proved.
-/

open Cslib.Algorithms.Lean.Online.EligibleMachines

namespace CSLibExtTest.Algorithms.Lean.Online.EligibleMachines

-- The rule that prefers machine `0`.
private def preferZero : Rule (Fin 2) := fun _ s => if (0 : Fin 2) ∈ s then 0 else 1

-- Two machines, two jobs.
example : load preferZero [({0, 1} : Finset (Fin 2)), {0}] 0 = 2 := by
  simp [load, history, preferZero]

-- A rule that takes some eligible machine.
private noncomputable def someRule {m : ℕ} [NeZero m] : Rule (Fin m) := fun _ s =>
  if h : s.Nonempty then h.choose else 0

private theorem someRule_isValid {m : ℕ} [NeZero m] : (someRule (m := m)).IsValid :=
  fun _ s hs => by simp only [someRule, hs, ↓reduceDIte]; exact hs.choose_spec

-- Eight machines.
example : ∃ J : List (Finset (Fin (2 ^ 3))), J.length = 2 ^ 3 ∧ (∀ s ∈ J, s.Nonempty) ∧
    (∃ F : List (Fin (2 ^ 3)), F.Nodup ∧ List.Forall₂ (fun a s => a ∈ s) F J) ∧
    ∃ a, 3 + 1 ≤ load someRule J a :=
  exists_le_load 3 someRule someRule_isValid

end CSLibExtTest.Algorithms.Lean.Online.EligibleMachines
