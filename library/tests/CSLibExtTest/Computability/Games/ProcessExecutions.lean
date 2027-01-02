/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.ProcessExecutions

namespace Cslib.Games.ParameterizedSynthesis

private def pop : Population ℕ where
  system := {0}
  environment := {1}
  mixed := {2}
  system_environment := by decide
  system_mixed := by decide
  environment_mixed := by decide

private theorem shared :
    (Sum.inl (), 2) ∈ pop.systemEvents Unit Unit ∧
      (Sum.inr (), 2) ∈ pop.environmentEvents Unit Unit :=
  (pop.shared_iff_mem_mixed () () 2).mpr (by simp [pop])

private def sys : pop.Event Unit Unit := ⟨(.inl (), 2), Or.inl shared.1⟩
private def env : pop.Event Unit Unit := ⟨(.inr (), 2), Or.inr shared.2⟩

example : (pop.finiteExecutionEquiv Unit Unit [sys, env]).val.toList =
    [(.inl (), 2), (.inr (), 2)] := rfl

example : pop.Execution Unit Unit := .inl [env, sys]
example : pop.Execution Unit Unit := .inr ⟨fun _ => sys⟩
example : pop.Execution Empty Empty := .inl []

example : pop.Event Unit Unit := ⟨(.inl (), 0), by simp [Population.systemEvents, pop]⟩
example : pop.Event Unit Unit := ⟨(.inr (), 1), by simp [Population.environmentEvents, pop]⟩

example : (Sum.inl (), 1) ∉ pop.systemEvents Unit Unit ∪ pop.environmentEvents Unit Unit := by
  simp [Population.systemEvents, Population.environmentEvents, pop]

example : (Sum.inr (), 0) ∉ pop.systemEvents Unit Unit ∪ pop.environmentEvents Unit Unit := by
  simp [Population.systemEvents, Population.environmentEvents, pop]

example : (Sum.inl (), 3) ∉ pop.systemEvents Unit Unit ∪ pop.environmentEvents Unit Unit := by
  simp [Population.systemEvents, Population.environmentEvents, pop]

end Cslib.Games.ParameterizedSynthesis
