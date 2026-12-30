/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SobolevMorrey.BoxAverage

/-! # Cancellation against constant inputs with zero weak derivative -/

open MeasureTheory Set MathlibExt.Analysis.BoxKernel
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)

example {n : ℕ} {a b : Fin n → ℝ} {Ω : Set (E n)} {x : E n}
    {H : Fin n → E n → ℝ} (hs : ∀ i, BoxTest a b (H i))
    (hf : Fits Ω x 1 a b) (hu : MemLp (fun _ => (1 : ℝ)) 2 (volume.restrict Ω))
    (hg : ∀ i, IsWeakDerivOn Ω (Pi.single i 2) (fun _ => 1) (fun _ => 0)) :
    avg Ω 1 (fun v => ∑ i, mixedDeriv (Pi.single i 2) (H i) v) (fun _ => 1) x = 0 := by
  rw [avg_of_pure_sum hs hf (show (1 : ℝ) ∈ Ioc 0 1 from ⟨one_pos, le_rfl⟩)
    hu hg (fun _ => rfl)]
  simp [avg]
