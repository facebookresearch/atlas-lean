/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.SubmodularMultilinearExtension

/-! # The submodular extension does not require normalization or nonnegativity. -/

open Cslib.Algorithms.Lean.MaxNTimesCoverage Cslib.Algorithms.Lean.Submodularity
open MetaMathlibExt.SetFunction MvPolynomial MeasureTheory
open scoped unitInterval

-- The negative constant function is submodular and stays constant on the whole cube.
example {E : Type*} [Fintype E] [DecidableEq E] (p : E → I) :
    eval (fun i => (p i : ℝ)) (multilinearExtension fun _ : Finset E => -1) = -1 := by
  have hf : IsSubmodular (fun _ : Finset E => (-1 : ℝ)) := fun _ _ _ _ _ => le_rfl
  obtain ⟨_, _, _, _, h⟩ := multilinearExtension_of_isSubmodular hf
  rw [(h p).1]
  simp
