/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Epistemic.CommonKnowledgeStages
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

namespace Cslib.Epistemic.CommonKnowledgeStagesTests

section

variable {World Atom Agent : Type*} (M : Model World Atom Agent) (G : Set Agent) (S : Set World)

example : commonKnowledgeStage M G S 0 = S := rfl

example (k : ℕ) : commonKnowledgeStage M G S (k + 1) =
    S ∩ {w | ∀ v, groupRel M G w v → v ∈ commonKnowledgeStage M G S k} := rfl

example [Fintype World] [Fintype G] [∀ i : G, DecidableRel (M.rel i)]
    [DecidablePred (· ∈ S)] (k : ℕ) : DecidablePred (· ∈ commonKnowledgeStage M G S k) :=
  inferInstance

end

-- An infinite agent type, with the edges 0 → 1 and 1 → 2 supplied by different agents.
private def chain : Model (Fin 3) Unit ℕ where
  rel i w v := i = w.val ∧ v.val = w.val + 1
  valuation _ _ := False
  nonempty_world := ⟨0⟩

local instance instDecidableRelChain (i : ℕ) : DecidableRel (chain.rel i) := fun w v =>
  inferInstanceAs (Decidable (i = w.val ∧ v.val = w.val + 1))

private abbrev event : Set (Fin 3) := {w | w.val < 2}

-- The empty group gives a vacuous step but does not remove the guard.
example : 2 ∈ everyoneKnows chain ∅ event := by decide
example : 2 ∉ commonKnowledgeStage chain ∅ event 1 := by decide
example : 1 ∈ commonKnowledgeStage chain ∅ event 2 := by decide

-- The sink passes the successor test, but fails the guard even for a nonempty group.
example : 2 ∈ everyoneKnows chain {0, 1} event := by decide
example : 2 ∉ commonKnowledgeStage chain {0, 1} event 1 := by decide

-- World 1 fails on the first step, and 0 only on the second. Removing agent 1 breaks the path.
example : 1 ∈ commonKnowledgeStage chain {0, 1} event 0 := by decide
example : 1 ∉ commonKnowledgeStage chain {0, 1} event 1 := by decide
example : 0 ∈ commonKnowledgeStage chain {0, 1} event 1 := by decide
example : 0 ∉ commonKnowledgeStage chain {0, 1} event 2 := by decide
example : 0 ∈ commonKnowledgeStage chain {0} event 2 := by decide

end Cslib.Epistemic.CommonKnowledgeStagesTests
