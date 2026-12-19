/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OrthogonalSpikePearson

open InformationTheory Real MeasureTheory Finset

-- Hiding a common shift among three coordinates divides the single-coordinate cost by three.
example (τ : ℝ) := by
  have h := (orthogonal_spike_pearson (J := Fin 3) (fun _ => τ) (fun _ => (1 : ℝ) / 3)
    (by norm_num) (by norm_num)).2.2.2 τ (by simp)
  norm_num at h
  exact h
