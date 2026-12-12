/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CaputoDeriv

/-!
# Caputo-derivative checks

Focused checks for `MathlibExt.Analysis.Calculus.CaputoDeriv`: a constant history has Caputo
derivative `0` at every positive time, and at order `1` the predicate is `HasDerivAt`.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Analysis.Calculus.CaputoDeriv

open MetaMathlibExt

/-- A constant history has Caputo derivative `0` at every positive time, for every order in
`(0, 1]`. -/
theorem hasCaputoDerivAt_const {u c t : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (ht : 0 < t) :
    HasCaputoDerivAt u (fun _ => c) 0 t := by
  refine ⟨ht, ?_⟩
  split_ifs with h
  · exact hasDerivAt_const t c
  · exact ⟨hu, lt_of_le_of_ne hu1 h, differentiableOn_const c, by simp, by simp⟩

/-- At order `1` the Caputo derivative is the ordinary derivative. -/
theorem hasCaputoDerivAt_one_iff {f : ℝ → ℝ} {v t : ℝ} (ht : 0 < t) :
    HasCaputoDerivAt 1 f v t ↔ HasDerivAt f v t := by
  simp [HasCaputoDerivAt, ht]

end MathlibExtTest.Analysis.Calculus.CaputoDeriv
