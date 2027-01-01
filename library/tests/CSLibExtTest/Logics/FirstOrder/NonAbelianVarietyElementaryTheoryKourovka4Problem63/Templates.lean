/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.NonAbelianVarietyElementaryTheoryKourovka4Problem63.Templates

open Cslib.GroupInterpretation.Machine Cslib.Decidability
open MathlibExt.GroupTheory.PrenexSentenceShared

example : ∃ f : ℕ → PrenexSentence, Primrec f ∧ ∀ n (H : Type) [Group H], (f n).HoldsIn H := by
  obtain ⟨f, hf, h⟩ := sentences [.dec 0]
  refine ⟨f, hf, fun n H _ ↦ (h n H).mpr fun g z ↦ ?_⟩
  exact avoid_of_halt g (counterEval_dom_iff.mpr ⟨1, le_rfl⟩) z
