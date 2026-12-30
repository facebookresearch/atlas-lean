/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitePartialAction

open FreeLinearAction

/-- An inverse domain request supplies an actual preimage in the positive graph. The requested
vector is generated, and a fresh reserve remains available. -/
example (v : V) : ∃ E, Stage E ∧ Reserve E ∧ Generated E v ∧ ∃ y, E (0, true) y v := by
  obtain ⟨_, h, hs⟩ := initial
  obtain ⟨E, _, hd, hr, hv, y, e⟩ := h.fill hs (0, false) v
  exact ⟨E, hd, hr, hv, y, hd.flip e⟩
