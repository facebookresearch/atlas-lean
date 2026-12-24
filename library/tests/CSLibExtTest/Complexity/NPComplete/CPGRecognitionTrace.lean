/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CPGRecognitionTrace

/-! # Trace tests for CPG recognition -/

open MetaMathlibExt.Complexity.NPComplete.CPGRecognition.Certificate

-- Endpoint-to-interior contacts are permitted.
example : Separated ((0, 0), [(1, 0)], (2, 0)) ((1, 0), [], (1, 1)) := by
  simp [Separated, steps, points]

-- A reversed unit edge is shared in the undirected grid.
example : ¬ Separated ((0, 0), [], (1, 0)) ((1, 0), [], (0, 0)) := by
  simp [Separated, steps, points]

example : ¬ Valid 2 ((0, 0), [], (1, 1)) := by
  simp [Valid, steps, points, Step, MetaMathlibExt.Complexity.NPComplete.BkVPGRecognition.GridAdj]

example : ¬ Valid 2 ((0, 0), [(1, 0)], (0, 0)) := by
  simp [Valid, points]
