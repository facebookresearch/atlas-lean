/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CPGRecognitionVerifier

/-! # Boolean certificate check on edgeless inputs and missing traces -/

open MetaMathlibExt.Complexity.NPComplete.CPGRecognition Certificate

example (n : ℕ) : check (n, []) (0, []) = true := by
  rw [check_eq_true]
  simp [Accept, Good, WellFormed, labels]

example : check (2, [(0, 1)]) (3, []) = false := by
  rw [Bool.eq_false_iff, ne_eq, check_eq_true]
  intro h
  obtain ⟨r, hr, _⟩ := h.2.1 1 (by simp [labels])
  simp at hr
