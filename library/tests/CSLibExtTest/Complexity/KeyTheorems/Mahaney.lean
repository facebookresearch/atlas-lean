/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Mahaney

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.Mahaney

example (L : DecisionProblem) (hs : Sparse L) (hc : NPComplete L) :
    IsPolyTime L := by
  have h := hc.1
  rw [← mahaney ⟨L, hs, hc⟩] at h
  exact h

example (hne : P ≠ NP) (L : DecisionProblem) (hc : NPComplete L) :
    ¬ Sparse L :=
  fun hs => hne (mahaney ⟨L, hs, hc⟩)

example (hs : ∃ L, Sparse L ∧ NPComplete L) (A : DecisionProblem) :
    A ∈ NP ↔ A ∈ P := by
  rw [mahaney hs]
