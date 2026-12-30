/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Propagation

open MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free

open Cell

example : ∃ s, Tight s true true true true ∧ Signals s false false true true :=
  realize false false true true true true (by simp) (by decide)

example (s : ℕ → Bool) : ¬ Tight s false false true true := by
  intro hs
  obtain ⟨w, n, _, hw, he⟩ := read hs
  simp [east, hw rfl] at he
