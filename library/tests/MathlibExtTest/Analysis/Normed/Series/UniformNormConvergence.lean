/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Normed.Series.UniformNormConvergence
import Mathlib.Analysis.Normed.Field.Basic

open UniformApproximation Filter Topology

-- Uniform convergence on the empty set does not constrain any of the functions.
example {X : Type*} (F : ℕ → X → ℝ) (f : X → ℝ) : TendstoUniformlyOn F f atTop ∅ := by
  apply (tendstoUniformlyOn_iff_tendsto_supNormOn_sub (F := F) (f := f)).mpr
  simp

-- Differences can vanish even if each function is unbounded.
example : ∃ f : ℝ → ℝ, TendstoUniformlyOn (fun _ : ℕ => id) f atTop Set.univ := by
  apply (exists_uniformLimit_iff_tendsto_supNormOn_sub (F := fun _ : ℕ => @id ℝ)).mpr
  simp
