/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CPGRecognitionCertificate

/-! # Certificates for isolated vertices and missing labels -/

open MetaMathlibExt.Complexity.NPComplete.CPGRecognition Certificate

-- Isolates alone need neither a positive grid side nor any paths in the certificate.
example (n : ℕ) : CPGRecognitionFeasible (n, []) := by
  apply (sound (i := (n, [])) (c := (0, [])) ?_).2
  simp [Accept, Good, WellFormed, labels]

-- With an edge, an empty path list cannot cover the labels.
example : ¬ Accept (2, [(0, 1)]) (5, []) := by
  intro h
  obtain ⟨r, hr, _⟩ := h.2.1 0 (by simp [labels])
  simp at hr

-- A reversed duplicate is rejected regardless of the certificate.
example (c : Witness) : ¬ Accept (2, [(0, 1), (1, 0)]) c := by
  simp [Accept, WellFormed]
