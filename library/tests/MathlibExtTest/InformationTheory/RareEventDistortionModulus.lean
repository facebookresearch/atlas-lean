/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.RareEventDistortionModulus

open InformationTheory MeasureTheory Filter
open scoped ENNReal Topology

-- No moment beyond a finite expected cost is assumed.
example {A : Type*} [MeasurableSpace A] (μ : Measure A) (U : A → ℝ≥0∞) (h : Measurable U)
    (hf : ∫⁻ x, U x ∂μ ≠ ⊤) := (rare_event_distortion_modulus μ U h hf).2
